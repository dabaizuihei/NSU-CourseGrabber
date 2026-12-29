#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
选课系统抢课脚本（通用可配置版 · 多课程支持）
------------------------------------------------
针对学校选课系统 /xsxk 的体育/公共选修课抢课脚本。

【设计思路】
  1. 所有需要修改的参数都在 config.toml 中（TOML 格式，支持 # 注释），
     本文件无需改动
  2. 登录令牌（token）由用户在浏览器手动登录后获取，脚本不涉及密码/验证码
  3. 选课接口的 secretVal 参数每次查询都会变化，因此脚本在抢课过程中
     会定期重新查询课程列表，确保提交时使用最新的 secretVal

【多课程支持】
  - config.toml 中使用 [[courses]] 数组表配置多门课程（每门课一段）
  - 课程按 priority 从小到大排序（未写 priority 时按书写顺序，越靠前优先级越高）
  - 每一轮按优先级依次尝试尚未抢到的课程：提交返回 200（进入选课队列）的
    课程会占用一个「目标名额」并进入待确认状态；名额占满后，本轮不再尝试
    更低优先级的课程。高优先级课程返回失败（未开始 / 已满等）时，同一轮
    会继续尝试下一门课程
  - 等待确认期间，其他课程仍会继续尝试（不会因为等一门课的确认而停住）
  - 在「已选课程」列表中确认到的课程数达到 target_count 后脚本自动退出
    （target_count 默认等于配置的课程数，即全部抢到才退出）

【执行流程】
  1. 读取并解析 config.toml，校验必填项与课程配置
  2. 用服务器时间校准本地时钟偏移（避免本机时间不准导致开抢时机偏晚）
  3. 启动预检：验证登录状态与课程列表、逐门课程匹配目标教学班并读取已选列表
     （登录失效或列表持续失败会在等待开抢前报错退出）
  4. 等待到 grab_time - pre_start_seconds 时刻，提前进入高频试探
  5. 循环：按优先级逐门课程刷新 secretVal → 提交选课 → 处理结果 → 轮询确认
  6. 抢到的课程数达到 target_count 后自动退出

【错误提示约定】
  脚本对常见失败原因（登录状态失效、网络异常、课程未找到、时间未到等）
  都会在日志中给出可能原因和处理建议，方便排查。

【文案与标点约定】
  日志统一使用全角标点（：，。；（）「」），进行中的动作以“…”结尾，
  其余完整句子以“。”结尾，不使用感叹号或 ASCII 箭头符号。
"""

import json
import math
import os
import re
import sys
import time
import datetime
import logging
import argparse
import http.client
try:
    import tomllib  # Python 3.11+ 标准库
except ModuleNotFoundError:
    import tomli as tomllib  # Python 3.10 及以下需 pip install tomli
import urllib.request
import urllib.parse
import urllib.error

# ----------------------------------------------------------------
# 路径与常量
# ----------------------------------------------------------------
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(BASE_DIR, "config.toml")
LOG_DIR = os.path.join(BASE_DIR, "logs")

# 模拟浏览器 UA，部分服务器会拦截无 UA 或脚本特征的请求
UA = ("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/125.0.0.0 Safari/537.36")

# 等待阶段重新校准时钟偏移的间隔（秒），防止长时间挂机后本地时钟漂移
TIME_RECALIBRATE_INTERVAL = 300

# 连续多少次获取课程列表/匹配教学班失败，且至少持续多少秒后才放弃该课程
LIST_FAIL_LIMIT = 5
LIST_FAIL_MIN_SECONDS = 5.0

# 课程失败原因对应的中文说明（用于结束汇总）
FAIL_REASON_TEXT = {
    "unconfirmed": "入队后未确认选上",
    "list": "无法获取课程列表或未匹配到教学班",
    "max_attempts": "已达最大尝试次数",
    "auth": "重试后仍登录状态失效",
}


def _fmt_num(value):
    """日志中数值统一显示：整数不带小数点（5.0 -> 5），小数保留有效位（0.5 -> 0.5）。"""
    text = ("%.3f" % float(value)).rstrip("0").rstrip(".")
    return text or "0"


def _error_desc(code):
    """把内部错误码（-1/-2/-3）转成可读说明，避免直接暴露给用户。"""
    return {
        -1: "未知异常",
        -2: "网络错误",
        -3: "返回内容不是JSON",
    }.get(code, "code={}".format(code))


def _is_login_failure(code):
    """401/402/403 或返回非 JSON（疑似被重定向到登录页）都按登录状态失效处理。"""
    return code in (401, 402, 403) or code == -3


def _auth_code_text(code):
    """把登录状态失效的错误码转成日志里可读的说明。"""
    if code == -3:
        return "返回内容不是JSON，疑似跳转登录页"
    if code is None:
        return "未知原因"
    return "code={}".format(code)


# ----------------------------------------------------------------
# 配置解析（TOML 格式）
# ----------------------------------------------------------------
def _config_error(msg):
    print("[配置错误] {}".format(msg))
    sys.exit(1)


def load_config(path):
    """
    读取并解析 TOML 格式配置文件（config.toml）。

    TOML 是 Python 3.11+ 标准库原生支持的配置格式：
      - 注释用 # 开头
      - 字符串用双引号包裹，数字直接书写（解析后自动为 int/float）
      - 用 [section] 分段组织配置
    解析失败时打印具体行号和常见原因后退出。
    """
    if not os.path.exists(path):
        print("[配置错误] 找不到配置文件：{}。".format(os.path.basename(path)))
        print("          请确认脚本目录下存在 {}。".format(os.path.basename(path)))
        sys.exit(1)
    try:
        # tomllib 要求以二进制模式打开
        with open(path, "rb") as f:
            cfg = tomllib.load(f)
    except tomllib.TOMLDecodeError as e:
        # 部分 Python 版本的 TOMLDecodeError 没有 lineno 属性，
        # 这里做兼容处理，避免解析报错时又抛出 AttributeError
        msg = str(e)
        lineno = getattr(e, "lineno", None)
        if lineno is None:
            m = re.search(r"line\s+(\d+)", msg, re.IGNORECASE)
            lineno = int(m.group(1)) if m else None
        print("[配置错误] {} 格式有误，无法解析。".format(os.path.basename(path)))
        if lineno is not None:
            print("          错误位置：第 {} 行".format(lineno))
        print("          错误详情：{}".format(msg))
        print("          常见原因：字符串漏了双引号、[section] 不匹配、")
        print("                    键值后多了逗号等。")
        print("          提示：可对照 config.toml 中的注释示例检查。")
        sys.exit(1)

    # 将 [grab] 段的键提升到顶层，保持脚本内部读取方式不变
    # （config.toml 中用 [grab] 分组更清晰，脚本读取时无需关心分组）
    grab_cfg = cfg.pop("grab", {})
    if not isinstance(grab_cfg, dict):
        _config_error("[grab] 配置段格式有误，应为表（[grab]）。")
    cfg.update(grab_cfg)
    return cfg


class CourseTask:
    """一门待抢课程及其运行期状态。"""

    def __init__(self, kch, kxh, clazz_type, campus, priority, order):
        self.kch = kch
        self.kxh = kxh
        self.clazz_type = clazz_type
        self.campus = campus
        self.priority = priority
        self.order = order
        self.label = "KCH={} KXH={}".format(kch, kxh)
        self.name = ""
        # 课程状态: active（待尝试）/ pending（入队待确认）/
        #           final_check（最后一次复查中）/ grabbed（已抢到）/ failed（已放弃）
        self.state = "active"
        self.attempts = 0              # 已提交尝试次数（不含等待确认的时间）
        self.list_fail_streak = 0      # 连续获取课程列表/匹配教学班失败次数
        self.list_fail_started = None  # 本轮连续失败的起始时间（time.time()）
        self.unconfirmed = 0           # 连续「入队但未确认选上」次数
        self.target_cache = None       # 最近一次获取的教学班信息（含 secretVal）
        self.last_refresh_attempt = -10 ** 9
        self.pending_deadline = 0.0    # 待确认/最终复查的截止时间（time.time()）
        self.fail_reason = None
        self.auth_code = None          # 最近一次失败是否由登录状态失效/疑似登录页导致
        self.last_status = "等待首次尝试"
        self.logged_events = set()     # 已打印过的结果类型，避免反复切换时重复刷屏
        self.last_target_id = None     # 已打印过的教学班 ID
        self.auth_warned = False       # 是否已打印过该课程的登录失效详细提示
        self.preflight_warned = False  # 启动预检是否已提示过未匹配/信息不完整

    @property
    def display_name(self):
        """日志中统一显示的课程名；启动时取不到名字则回退为 KCH/KXH。"""
        return self.name or self.label


def build_course_tasks(cfg):
    """
    解析配置中的 [[courses]] 数组表，返回按优先级排序后的 CourseTask 列表。

    每门课必须写在各自的 [[courses]] 段内，必填 KCH、KXH、
    teaching_class_type、campus；可选 priority（整数，越小优先级越高，
    默认按书写顺序 1,2,3...）。
    """
    if "course" in cfg:
        _config_error("不再支持旧版 [course] / [[course]] 配置，请改用 [[courses]] 数组表。")
    legacy_keys = [key for key in ("teaching_class_type", "campus") if key in cfg]
    if legacy_keys:
        _config_error("不再支持在顶部配置 {}，请写入每门课程的 [[courses]] 段内。".format(
            "、".join(legacy_keys)))
    raw_courses = cfg.get("courses")
    if raw_courses is None:
        _config_error("缺少课程配置：请在 config.toml 中用 [[courses]] 配置至少一门课程。")
    if not isinstance(raw_courses, list) or not raw_courses:
        _config_error("课程配置格式有误：请使用数组表语法 [[courses]]（每门课写一段 [[courses]]）。")

    tasks = []
    seen = set()
    for idx, item in enumerate(raw_courses):
        if not isinstance(item, dict):
            _config_error("第 {} 门课程配置格式有误。".format(idx + 1))
        kch = item.get("KCH")
        kxh = item.get("KXH")
        if kch is None or kxh is None or not str(kch).strip() or not str(kxh).strip():
            _config_error("第 {} 门课程缺少 KCH 或 KXH。".format(idx + 1))
        kch = str(kch).strip()
        kxh = str(kxh).strip()
        if (kch, kxh) in seen:
            _config_error("课程配置重复：KCH={} KXH={}（同一教学班只能配置一次）。".format(kch, kxh))
        seen.add((kch, kxh))

        raw_type = item.get("teaching_class_type")
        if raw_type is None or not str(raw_type).strip():
            _config_error(
                "第 {} 门课程缺少 teaching_class_type，请在对应的 [[courses]] 段内补充。".format(idx + 1))
        clazz_type = str(raw_type).strip()

        raw_campus = item.get("campus")
        if raw_campus is None or not str(raw_campus).strip():
            _config_error(
                "第 {} 门课程缺少 campus，请在对应的 [[courses]] 段内补充（一般为 \"1\"）。".format(idx + 1))
        campus = str(raw_campus).strip()

        priority = item.get("priority", idx + 1)
        try:
            priority = int(priority)
        except (TypeError, ValueError, OverflowError):
            _config_error("第 {} 门课程的 priority 必须是整数。".format(idx + 1))

        tasks.append(CourseTask(kch, kxh, clazz_type, campus, priority, idx))

    tasks.sort(key=lambda c: (c.priority, c.order))
    return tasks


# ----------------------------------------------------------------
# 日志
# ----------------------------------------------------------------
def setup_logger():
    """初始化日志：同时输出到控制台和 logs/ 目录下的时间戳文件。"""
    os.makedirs(LOG_DIR, exist_ok=True)
    log_file = os.path.join(
        LOG_DIR, "grab_{}.log".format(
            datetime.datetime.now().strftime("%Y%m%d_%H%M%S")))
    logger = logging.getLogger("grab")
    logger.setLevel(logging.INFO)
    fmt = logging.Formatter("%(asctime)s [%(levelname)s] %(message)s",
                            datefmt="%Y-%m-%d %H:%M:%S")
    # 控制台输出
    ch = logging.StreamHandler(sys.stdout)
    ch.setFormatter(fmt)
    # 文件输出（UTF-8，中文不乱码）
    fh = logging.FileHandler(log_file, encoding="utf-8")
    fh.setFormatter(fmt)
    logger.addHandler(ch)
    logger.addHandler(fh)
    return logger, log_file


def parse_time(value):
    """
    将 'YYYY-MM-DD HH:MM:SS' 字符串（或 TOML 原生日期时间）解析为 datetime 对象。
    格式错误时以统一的 [配置错误] 格式提示并退出。
    """
    if isinstance(value, datetime.datetime):
        dt = value
        if dt.tzinfo is not None:
            # TOML 带时区的日期时间统一转成本地时区的无时区时间
            dt = dt.astimezone().replace(tzinfo=None)
        return dt
    try:
        return datetime.datetime.strptime(str(value).strip(), "%Y-%m-%d %H:%M:%S")
    except (ValueError, AttributeError):
        _config_error("时间格式错误：{}（应为 YYYY-MM-DD HH:MM:SS，如 2026-09-14 13:00:00）。".format(value))


def parse_runtime_config(cfg):
    """
    解析并校验时间/频率类配置。

    该函数在日志系统初始化之前调用，所有配置错误都统一使用
    “无时间戳的 [配置错误]” 输出，避免出现两套错误格式。
    """
    grab_dt = parse_time(cfg["grab_time"])
    end_dt = parse_time(cfg.get("end_time", "2099-01-01 00:00:00"))
    try:
        pre_start = float(cfg.get("pre_start_seconds", 5))
        interval = float(cfg.get("retry_interval", 0.5))
        max_attempts = int(cfg.get("max_attempts", 1200))
        refresh_every = int(cfg.get("secret_refresh_every", 3))
        confirm_timeout = float(cfg.get("confirm_timeout", 8))
        max_unconfirmed = int(cfg.get("max_unconfirmed", 3))
    except (TypeError, ValueError, OverflowError) as e:
        _config_error("配置项数值格式有误：{}。".format(e))
    try:
        timeout = float(cfg.get("request_timeout", 15))
    except (TypeError, ValueError, OverflowError):
        _config_error("request_timeout 必须是数字。")
    for name, value in (("pre_start_seconds", pre_start),
                        ("retry_interval", interval),
                        ("confirm_timeout", confirm_timeout),
                        ("request_timeout", timeout)):
        if not math.isfinite(value):
            _config_error("{} 必须是有限数字。".format(name))
    if interval <= 0:
        _config_error("retry_interval 必须大于 0。")
    if timeout <= 0:
        _config_error("request_timeout 必须大于 0。")
    if max_attempts < 1:
        _config_error("max_attempts 必须 >= 1。")
    if pre_start < 0:
        pre_start = 0.0
    refresh_every = max(1, refresh_every)
    max_unconfirmed = max(1, max_unconfirmed)
    confirm_timeout = max(0.0, confirm_timeout)
    return {
        "grab_dt": grab_dt,
        "end_dt": end_dt,
        "pre_start": pre_start,
        "interval": interval,
        "max_attempts": max_attempts,
        "refresh_every": refresh_every,
        "confirm_timeout": confirm_timeout,
        "max_unconfirmed": max_unconfirmed,
        "request_timeout": timeout,
    }


# ----------------------------------------------------------------
# 核心抢课类
# ----------------------------------------------------------------
class Grabber:
    def __init__(self, cfg, logger, courses, target_count, runtime):
        self.cfg = cfg
        self.log = logger
        self.courses = courses            # 已按优先级排序的 CourseTask 列表
        self.target_count = target_count  # 目标抢到的课程数
        self.runtime = runtime            # 解析并校验后的时间/频率配置
        raw_base = cfg.get("base_url")
        self.base = raw_base.strip().rstrip("/") if isinstance(raw_base, str) else ""
        raw_token = cfg.get("token")
        self.token = raw_token.strip() if isinstance(raw_token, str) else ""
        raw_batch = cfg.get("batch_id")
        self.batch_id = raw_batch.strip() if isinstance(raw_batch, str) else ""
        self.timeout = runtime["request_timeout"]
        # 服务器时间与本地时间的偏移量（毫秒），由 calibrate_time() 校准
        self.offset_ms = 0
        # 是否已打印过登录令牌失效的详细提示（避免重复刷屏）
        self._token_warned = False
        # 是否已打印过登录状态失效（401/402/403/-3）的重试提示
        self._auth_warned = False
        # 上一次已选列表查询错误（用于抑制重复告警）
        self._poll_error = None
        # 最近一次已选列表查询的结果（None 表示成功）
        self._last_poll_code = None
        self._last_poll_msg = ""
        # 已选列表连续查询失败的次数与起始时间
        self._poll_fail_streak = 0
        self._poll_fail_started = None
        # 公共请求头：token 放在 Authorization，轮次 ID 放在 batchId
        self.headers = {
            "Authorization": self.token,
            "batchId": self.batch_id,
            "User-Agent": UA,
        }

    # ---------------------- 网络请求层 ----------------------

    def post(self, path, data, as_json=False):
        """
        统一的 POST 请求封装。

        参数:
          path    - 接口路径，如 /elective/clazz/list
          data    - 请求体（字典）
          as_json - True 发送 JSON 格式；False 发送表单格式（与前端行为一致）

        返回:
          接口返回的 JSON 字典；请求失败时返回 {"code": -1, ...} 并在
          msg 中带上原因，绝不抛出异常中断主流程。
        """
        raw_bytes = None
        try:
            if as_json:
                body = json.dumps(data).encode("utf-8")
                content_type = "application/json"
            else:
                body = urllib.parse.urlencode(data).encode("utf-8")
                content_type = "application/x-www-form-urlencoded"

            req = urllib.request.Request(
                self.base + path, data=body,
                headers={**self.headers, "Content-Type": content_type})
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                raw_bytes = resp.read()
        except urllib.error.HTTPError as e:
            # 服务器返回了非 2xx 状态码（如 401/403/500 等）
            try:
                body = e.read().decode("utf-8", "ignore")[:200]
            except Exception:
                body = ""
            return {"code": e.code, "msg": "HTTP {}".format(e.code),
                    "_raw": body}
        except urllib.error.URLError as e:
            # 网络层错误：DNS 失败、连接被拒、超时等
            return {"code": -2, "msg": "网络错误（{}）".format(e.reason)}
        except (http.client.HTTPException, OSError) as e:
            # 读取响应阶段可能抛出超时、连接重置、响应不完整等异常
            return {"code": -2, "msg": "网络错误（{}）".format(e)}
        except ValueError as e:
            # 请求地址或请求头无效等参数问题
            return {"code": -1, "msg": "请求参数无效（{}）".format(e)}
        except Exception as e:
            # 兜底捕获，避免脚本因未知异常退出
            return {"code": -1, "msg": "未知异常（{}）".format(e)}

        try:
            text = raw_bytes.decode("utf-8")
            result = json.loads(text)
        except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as e:
            # 服务器返回了非 JSON 内容（可能是 302 跳转到登录页 / 网关错误页）
            return {"code": -3, "msg": "返回内容不是JSON（可能已跳转登录页）",
                    "detail": str(e)}
        if not isinstance(result, dict):
            return {"code": -1, "msg": "响应格式异常（不是 JSON 对象）"}
        return result

    # ---------------------- 时间校准 ----------------------

    def server_now_ms(self):
        """获取服务器当前时间（毫秒时间戳）；失败返回 None。"""
        r = self.post("/web/now", {})
        if r.get("code") == 200:
            data = r.get("data")
            cur = data.get("currentTime") if isinstance(data, dict) else None
            if cur is not None:
                try:
                    return int(cur)
                except (TypeError, ValueError, OverflowError):
                    return None
        return None

    def _probe_offset(self):
        """
        请求一次服务器时间并估算本机与服务器的时钟偏移。
        用请求前后的本地时间中点与服务器时间对齐，减少网络往返耗时
        带来的偏移误差（直接拿请求前的本地时间相减会把延迟算进偏移里）。
        返回 (server_ms, offset_ms)；失败返回 (None, 0)。
        """
        t0 = time.time() * 1000.0
        server_ms = self.server_now_ms()
        t1 = time.time() * 1000.0
        if server_ms is None:
            return None, 0.0
        local_mid = (t0 + t1) / 2.0
        return server_ms, server_ms - local_mid

    def calibrate_time(self):
        """
        校准本地与服务器的时间偏移，同时验证网络是否连通。

        说明: /web/now 通常无需登录即可访问，因此这里能成功只能证明网络通；
              真正的登录令牌（token）有效性会在后续选课接口调用中体现（302/401）。
        """
        server_ms, offset = self._probe_offset()
        if server_ms is None:
            self.log.error("无法获取服务器时间。")
            self.log.error("可能原因：① 网络不通或系统维护；② 本机无法访问该域名。")
            self.log.error("处理建议：先用浏览器打开选课系统确认可访问，再重试。")
            sys.exit(1)
        self.offset_ms = offset
        self.log.info("服务器时间：%s", self._fmt_ms(server_ms))
        self.log.info("本地时间：%s", self._fmt_ms(server_ms - offset))
        self.log.info("时间偏移：%+.1f 秒（已自动校准，开抢以服务器时间为准）。",
                      offset / 1000.0)
        return server_ms

    def server_now(self):
        """返回校准后的服务器时间（datetime 对象）。"""
        return datetime.datetime.fromtimestamp(
            (time.time() * 1000 + self.offset_ms) / 1000.0)

    def try_recalibrate(self):
        """
        等待期间定期重新校准时钟偏移（长时间挂机时本地时钟可能漂移）。
        与 calibrate_time 不同：失败只警告、不退出，避免等待阶段因
        一次网络波动就终止整个抢课任务。
        """
        server_ms, offset = self._probe_offset()
        if server_ms is None:
            self.log.warning("重新校准时间失败（可能是网络波动），继续沿用上次偏移量。")
            return False
        self.offset_ms = offset
        self.log.info("等待期间重新校准：时间偏移 %+.1f 秒。",
                      offset / 1000.0)
        return True

    @staticmethod
    def _fmt_ms(ms):
        return datetime.datetime.fromtimestamp(ms / 1000.0).strftime(
            "%Y-%m-%d %H:%M:%S.%f")[:-3]

    # ---------------------- 选课业务接口 ----------------------

    @staticmethod
    def _kch_matches(item, kch):
        """行内有 KCH 时要求与目标课程号一致；接口未返回 KCH 时保持兼容。"""
        raw = item.get("KCH")
        if raw is None or str(raw).strip() == "":
            return True
        return str(raw).strip() == kch

    @classmethod
    def _match_target_in_rows(cls, rows, kch, kxh):
        """从课程列表 rows 中按 KCH + KXH 匹配目标教学班，返回 target 字典或 None。"""
        for c in rows or []:
            if not isinstance(c, dict):
                continue
            if not cls._kch_matches(c, kch):
                continue
            # 体育项目类返回结构：课程下有 tcList（多个教学班）
            for tc in c.get("tcList") or []:
                if not isinstance(tc, dict):
                    continue
                if not cls._kch_matches(tc, kch):
                    continue
                if str(tc.get("KXH")) == kxh:
                    # 课程名来自服务器：课程名 + 项目名 + 任课教师
                    name = "{} {}".format(c.get("KCM") or "",
                                          tc.get("sportName") or "").strip()
                    teacher = tc.get("SKJS") or ""
                    if teacher:
                        name = "{}-{}".format(name, teacher)
                    return {
                        "JXBID": tc.get("JXBID"),
                        "secretVal": tc.get("secretVal"),
                        "name": name,
                    }
            # 通用返回结构：课程本身就是一个教学班
            if str(c.get("KXH")) == kxh:
                return {
                    "JXBID": c.get("JXBID"),
                    "secretVal": c.get("secretVal"),
                    "name": str(c.get("KCM") or "").strip(),
                }
        return None

    def _request_target(self, course):
        """请求一次课程列表并匹配目标教学班，返回 (target, code, response)。"""
        data = {
            "teachingClassType": course.clazz_type,
            "pageNumber": 1,
            "pageSize": 200,
            "campus": course.campus,
            "KCH": course.kch,
        }
        r = self.post("/elective/clazz/list", data, as_json=True)
        code = r.get("code")
        if code != 200:
            return None, code, r
        data = r.get("data")
        rows = data.get("rows") if isinstance(data, dict) else None
        target = self._match_target_in_rows(rows, course.kch, course.kxh)
        return target, 200, r

    def fetch_target(self, course):
        """
        查询该课程的课程列表，定位目标教学班（按 KCH 课程号 + KXH 课序号匹配）。

        返回 (target, code):
          - 成功: ({"JXBID": ..., "secretVal": ..., "name": ...}, 200)
          - 列表接口失败: (None, 接口返回的 code)
          - 列表正常但未匹配到: (None, 200)
        注意: secretVal 每次查询都会变化，提交前必须重新获取，
              这也是脚本在抢课循环中定期刷新它的原因。
        """
        target, code, r = self._request_target(course)

        # 非 200：登录失效（含 -3 疑似跳转登录页）由调用方统一按登录状态重试处理；
        # 其他失败只在连续失败开始时输出一次详细原因。
        if code != 200:
            if not _is_login_failure(code):
                course.last_status = "课程列表查询失败（{}）".format(_error_desc(code))
                if course.list_fail_streak == 0:
                    self._log_list_error(r, course)
            return None, code

        if target is not None:
            course.preflight_warned = False
            return target, 200
        # 列表正常返回但没匹配到目标课程
        course.last_status = "未在课程列表中匹配到教学班"
        if course.list_fail_streak == 0 and not course.preflight_warned:
            self.log.warning("[%s] 未在课程列表中匹配到教学班。", course.display_name)
            self.log.warning("可能原因：① 课程号或课序号填错；② 该课程不在当前轮次或校区；③ 选课尚未开放，课程还未挂出。")
            self.log.warning("处理建议：核对 config.toml 中的 KCH/KXH，并对照选课页的课程列表确认。")
        return None, 200

    def _log_list_error(self, r, course):
        """根据列表接口返回码输出针对性的原因提示（登录失效由登录重试逻辑单独提示）。"""
        code = r.get("code")
        prefix = "[{}]".format(course.display_name)
        if code in (-2, -1):
            # 网络错误 / 未知异常：稍后自动重试
            reason = self._short_msg(r.get("msg") or _error_desc(code))
            self.log.warning("%s 课程列表查询失败：%s，稍后自动重试。",
                             prefix, reason)
        else:
            msg = self._short_msg(r.get("msg", "")) or "无"
            self.log.warning("%s 课程列表查询失败（code=%s，msg=%s）。",
                             prefix, code, msg)

    @staticmethod
    def _parse_selected(data):
        """从 /elective/select 的 data 中解析出已选课程的 (KCH, KXH) 集合。"""
        out = set()
        if isinstance(data, dict):
            data = data.get("rows") or data.get("list") or []
        if not isinstance(data, list):
            return out
        for item in data:
            if not isinstance(item, dict):
                continue
            kch = item.get("KCH")
            kxh = item.get("KXH")
            if kch is not None and kxh is not None:
                out.add((str(kch), str(kxh)))
            # 兼容已选列表里带 tcList 的嵌套结构
            for tc in item.get("tcList") or []:
                if isinstance(tc, dict):
                    tkch = tc.get("KCH", kch)
                    tkxh = tc.get("KXH")
                    if tkch is not None and tkxh is not None:
                        out.add((str(tkch), str(tkxh)))
        return out

    def poll_selected(self, initial=False):
        """
        查询一次「已选课程」列表，把已出现在列表里的目标课程标记为已抢到。
        到目标数量时直接以退出码 0 结束。
        成功返回本次新确认的课程数；查询失败返回 None（调用方不得把失败当作未确认）。
        """
        r = self.post("/elective/select", {})
        code = r.get("code")
        if _is_login_failure(code):
            # 登录状态失效可能是高并发被临时拦截，或已跳转登录页；不立即退出，
            # 记录到待确认课程上，后续继续轮询/重试。
            for c in self.courses:
                if c.state in ("pending", "final_check"):
                    c.auth_code = code
                    if code == -3:
                        c.last_status = "查询已选列表时疑似登录状态失效（返回内容不是JSON）"
                    else:
                        c.last_status = "查询已选列表时登录状态失效（code={}）".format(code)
            err_key = ("auth", code)
            if self._poll_error != err_key:
                if code == -3:
                    if not self._auth_warned:
                        self.log.warning("查询已选课程列表时疑似登录状态失效（返回内容不是JSON，"
                                         "可能已跳转登录页），可能登录令牌（token）已失效；"
                                         "不立即退出，继续重试…")
                        if not self._token_warned:
                            self._log_token_help()
                            self._token_warned = True
                        self._auth_warned = True
                    else:
                        self.log.warning("查询已选课程列表时疑似登录状态失效（返回内容不是JSON），稍后重试…")
                else:
                    if not self._auth_warned:
                        self.log.warning("查询已选课程列表时登录状态失效（code=%s），"
                                         "可能被高并发请求拦截，或登录令牌（token）已过期；"
                                         "不立即退出，继续重试…", code)
                        self._auth_warned = True
                    else:
                        self.log.warning("查询已选课程列表时登录状态失效（code=%s），稍后重试…", code)
                self._poll_error = err_key
            self._last_poll_code = code
            self._last_poll_msg = r.get("msg", "")
            self._record_poll_failure()
            return None
        if code != 200:
            reason = _error_desc(code)
            for c in self.courses:
                if c.state in ("pending", "final_check"):
                    c.last_status = "查询已选列表失败（{}）".format(reason)
            err_key = ("fail", code)
            if self._poll_error != err_key:
                if code < 0:
                    detail = self._short_msg(r.get("msg") or reason)
                    self.log.warning("查询已选课程列表失败：%s，稍后重试。", detail)
                else:
                    msg = self._short_msg(r.get("msg", "")) or "无"
                    self.log.warning("查询已选课程列表失败（code=%s，msg=%s），稍后重试。",
                                     code, msg)
                self._poll_error = err_key
            self._last_poll_code = code
            self._last_poll_msg = r.get("msg", "")
            self._record_poll_failure()
            return None
        self._poll_error = None
        self._auth_warned = False
        self._last_poll_code = None
        self._last_poll_msg = ""
        self._poll_fail_streak = 0
        self._poll_fail_started = None
        for c in self.courses:
            if c.state in ("pending", "final_check"):
                c.auth_code = None
        selected = self._parse_selected(r.get("data"))
        newly = 0
        for c in self.courses:
            if c.state == "grabbed":
                continue
            if (c.kch, c.kxh) not in selected:
                if c.state in ("pending", "final_check"):
                    c.last_status = ("等待确认" if c.state == "pending"
                                     else "入队未确认，最终复查中")
                continue
            was_failed = c.state == "failed"
            was_pending = c.state in ("pending", "final_check")
            c.state = "grabbed"
            c.fail_reason = None
            c.auth_code = None
            c.target_cache = None
            c.last_status = "已确认选上"
            newly += 1
            if initial:
                self.log.info("[%s] 目标课程已在已选列表中，无需抢课。", c.display_name)
            elif was_failed:
                self.log.info("[%s] 原已放弃的课程已在已选课程列表中确认，抢课成功。",
                              c.display_name)
            elif was_pending:
                self.log.info("[%s] 已在已选课程列表中确认，抢课成功。", c.display_name)
            else:
                self.log.info("[%s] 已在已选课程列表中确认到目标课程，抢课成功。",
                              c.display_name)

        got = self.grabbed_count()
        if newly:
            self.log.info("当前进度：已抢到 %d/%d 门课程。", got, self.target_count)
        if got >= self.target_count:
            self.log.info("已抢到 %d/%d 门课程，达到设定目标，自动退出。",
                          got, self.target_count)
            self._finish(0)
        return newly

    def submit(self, course, clazz_id, secret_val, is_confirm=False):
        """
        提交选课请求。

        参数:
          course     - CourseTask（取该课程的教学班类型）
          clazz_id   - 教学班 ID（JXBID）
          secret_val - 选课密钥（必须是最新查询得到的值）
          is_confirm - 是否携带 isConfirm=1（处理 code=301 需确认的场景）

        返回: 服务器 JSON 响应。
        """
        payload = {
            "clazzType": course.clazz_type,
            "clazzId": clazz_id,
            "secretVal": secret_val,
        }
        if is_confirm:
            payload["isConfirm"] = "1"
        return self.post("/elective/clazz/add", payload)

    # ---------------------- 状态与退出 ----------------------

    def grabbed_count(self):
        return sum(1 for c in self.courses if c.state == "grabbed")

    def occupied_slots(self):
        """已抢到 + 正在等待确认的课程数（占用目标名额）。"""
        return sum(1 for c in self.courses
                   if c.state in ("grabbed", "pending", "final_check"))

    def _log_token_help(self, level="warning"):
        """输出登录令牌失效时的通用原因与处理建议。"""
        emit = self.log.error if level == "error" else self.log.warning
        emit("可能原因：登录令牌（token）已过期、已在其他设备重新登录、"
             "高并发请求被服务器拦截，或服务器已将请求跳转到登录页。")
        emit("处理建议：重新登录选课系统，按 F12 在控制台执行 "
             "sessionStorage.getItem('token') 获取新登录令牌（token），"
             "更新 config.toml 后重新运行。")

    def _handle_auth_retry(self, course, code, prefix):
        """
        登录状态失效（401/402/403，或 -3 返回非 JSON 疑似跳转登录页）：
        不立即退出，记录到课程上并按重试间隔继续尝试；只有达到最大尝试次数后
        仍未恢复，才在最终汇总时提示登录状态失效并退出。
        每门课程只在第一次输出详细说明，后续连续重试不重复打印。
        """
        course.auth_code = code
        course.target_cache = None   # 下轮重新获取最新 secretVal，避免用旧缓存继续提交
        if code == -3:
            course.last_status = "疑似登录状态失效（返回内容不是JSON），继续重试"
        else:
            course.last_status = "登录状态失效（code={}），继续重试".format(code)
        if not course.auth_warned:
            if code == -3:
                self.log.warning("%s：疑似登录状态失效（返回内容不是JSON，可能已跳转登录页），"
                                 "可能登录令牌（token）已失效；不立即退出，按重试间隔继续尝试…",
                                 prefix)
                if not self._token_warned:
                    self._log_token_help()
                    self._token_warned = True
            else:
                self.log.warning("%s：登录状态失效（code=%s），可能被高并发请求拦截，"
                                 "或登录令牌（token）已过期；不立即退出，按重试间隔继续尝试…",
                                 prefix, code)
            course.auth_warned = True

    @staticmethod
    def _short_msg(msg, limit=60):
        """压缩服务器返回的 msg，避免日志行过长，并去掉句末重复的句号。"""
        text = str(msg or "").replace("\n", " ").strip().rstrip("。")
        if len(text) > limit:
            return text[:limit - 1] + "…"
        return text

    def _result_detail(self, code, msg=""):
        """把接口结果转成控制台可读的失败说明，避免直接暴露内部负数错误码。"""
        if code == -3:
            return "返回内容不是JSON（可能已跳转登录页）"
        if code in (-2, -1):
            short = self._short_msg(msg)
            return short or _error_desc(code)
        short = self._short_msg(msg)
        if short:
            return "code={}，msg={}".format(code, short)
        return "code={}".format(code)

    def _record_poll_failure(self):
        """记录一次已选列表查询失败（用于「次数 + 持续时间」放弃阈值）。"""
        if self._poll_fail_streak == 0:
            self._poll_fail_started = time.time()
        self._poll_fail_streak += 1

    def _poll_failure_exhausted(self):
        if self._poll_fail_started is None:
            return False
        return (self._poll_fail_streak >= LIST_FAIL_LIMIT and
                time.time() - self._poll_fail_started >= LIST_FAIL_MIN_SECONDS)

    def _exit_poll_failure(self):
        """已选列表查询长时间持续失败时，为避免无法确认/无限等待而退出。"""
        code = self._last_poll_code
        if _is_login_failure(code):
            self.log.error("重试后仍登录状态失效（%s），未达到目标数量 %d，脚本退出。",
                           _auth_code_text(code), self.target_count)
            self._log_token_help("error")
            self._finish(3)
        detail = self._result_detail(code, self._last_poll_msg)
        self.log.error("连续 %s 次且持续 %s 秒无法读取已选课程列表：%s，"
                       "为保证确认结果准确，脚本退出。",
                       self._poll_fail_streak, _fmt_num(LIST_FAIL_MIN_SECONDS), detail)
        self.log.error("处理建议：确认网络和选课系统可访问后重新运行。")
        self._finish(4)

    def _preflight_courses(self):
        """
        启动预检课程列表：逐门课程验证登录状态、课程列表可读并匹配目标教学班，
        同时预取课程名称用于启动概要。
        说明：列表返回正常但未匹配到教学班时，可能是配置有误或课程尚未挂出，
        这里只提示并继续；查询失败按 retry_interval 重试，最多 max_attempts 次，
        仍失败（含登录状态失效）则在等待开抢前退出。
        """
        max_attempts = self.runtime["max_attempts"]
        interval = self.runtime["interval"]
        for c in self.courses:
            last_code = None
            last_r = {}
            last_notice = None
            for attempt in range(max_attempts):
                target, code, r = self._request_target(c)
                last_code, last_r = code, r
                if code == 200:
                    if target and target.get("JXBID") and target.get("secretVal"):
                        name = target.get("name") or ""
                        if name:
                            c.name = name
                        c.preflight_warned = False
                        break
                    c.preflight_warned = True
                    if target is not None:
                        self.log.warning("[%s] 启动预检获取到的教学班信息不完整"
                                         "（缺少 JXBID 或 secretVal），开抢后会继续重试。",
                                         c.display_name)
                    else:
                        self.log.warning("[%s] 启动预检未在课程列表中匹配到教学班，"
                                         "可能是配置有误或课程尚未挂出；开抢后会继续尝试。",
                                         c.display_name)
                        self.log.warning("处理建议：核对 config.toml 中的 KCH、KXH、"
                                         "教学班类型和校区是否与选课页一致。")
                    break
                notice_key = (code, r.get("msg", ""))
                if notice_key != last_notice:
                    if _is_login_failure(code):
                        self.log.warning("[%s] 启动预检登录状态失效（%s），"
                                         "按重试间隔继续尝试…",
                                         c.display_name, _auth_code_text(code))
                    else:
                        detail = self._result_detail(code, r.get("msg", ""))
                        self.log.warning("[%s] 启动预检课程列表查询失败：%s，"
                                         "按重试间隔继续尝试…",
                                         c.display_name, detail)
                    last_notice = notice_key
                if attempt < max_attempts - 1:
                    time.sleep(interval)
            else:
                if _is_login_failure(last_code):
                    self.log.error("启动预检失败：重试后仍登录状态失效（%s），脚本退出。",
                                   _auth_code_text(last_code))
                    self._log_token_help("error")
                    sys.exit(3)
                detail = self._result_detail(last_code, last_r.get("msg", ""))
                self.log.error("[%s] 启动预检失败：课程列表查询失败：%s，未开始抢课。",
                               c.display_name, detail)
                self.log.error("处理建议：确认网络和选课系统可访问后重新运行。")
                sys.exit(4)

    def _preflight_selected(self):
        """启动预检已选列表：按重试配置读取当前已选课程；若目标已在列表中会直接正常退出。"""
        max_attempts = self.runtime["max_attempts"]
        interval = self.runtime["interval"]
        for attempt in range(max_attempts):
            result = self.poll_selected(initial=True)
            if result is not None:
                return
            if attempt < max_attempts - 1:
                time.sleep(interval)
        code = self._last_poll_code
        if _is_login_failure(code):
            self.log.error("启动预检失败：重试后仍登录状态失效（%s），脚本退出。",
                           _auth_code_text(code))
            self._log_token_help("error")
            sys.exit(3)
        detail = self._result_detail(code, self._last_poll_msg)
        self.log.error("启动预检失败：无法读取已选课程列表：%s，"
                       "无法确认当前已选状态，未开始抢课。", detail)
        self.log.error("处理建议：确认网络和选课系统可访问后重新运行。")
        sys.exit(4)

    def _finish(self, code):
        """打印最终汇总并以指定退出码结束。"""
        grabbed = [c for c in self.courses if c.state == "grabbed"]
        failed = [c for c in self.courses if c.state == "failed"]
        unfinished = [c for c in self.courses
                      if c.state in ("active", "pending", "final_check")]
        self.log.info("-" * 60)
        self.log.info("任务结束：已抢到 %d/%d 门课程（退出码 %d）。",
                      len(grabbed), self.target_count, code)
        for c in grabbed:
            self.log.info("  [已抢到] [%s]。", c.display_name)
        for c in failed:
            self.log.warning("  [未抢到] [%s]（原因：%s）。", c.display_name,
                             FAIL_REASON_TEXT.get(c.fail_reason,
                                                  c.fail_reason or "未知"))
        for c in unfinished:
            state_text = {
                "active": "进行中",
                "pending": "待确认",
                "final_check": "最终复查",
            }.get(c.state, c.state)
            self.log.warning("  [未完成] [%s]（%s，最近状态：%s）。",
                             c.display_name, state_text, c.last_status)
        self.log.info("-" * 60)
        sys.exit(code)

    def _finish_by_failures(self):
        """所有课程都已放弃且未达目标时，按失败原因返回对应退出码。"""
        if self.grabbed_count() >= self.target_count:
            self._finish(0)
        reasons = {c.fail_reason for c in self.courses if c.state == "failed"}
        if "auth" in reasons:
            codes = sorted({_auth_code_text(c.auth_code) for c in self.courses
                            if c.state == "failed" and c.fail_reason == "auth"
                            and c.auth_code is not None})
            self.log.error("重试后仍登录状态失效（%s），未达到目标数量 %d，脚本退出。",
                           "、".join(codes) or "登录状态失效", self.target_count)
            self._log_token_help("error")
            code = 3
        elif "list" in reasons:
            self.log.error("有课程因无法获取课程列表或未匹配到教学班而放弃，未达到目标数量 %d。",
                           self.target_count)
            self.log.error("处理建议：重新登录获取新的登录令牌（token），"
                           "并核对 config.toml 中的 KCH/KXH。")
            code = 4
        elif "unconfirmed" in reasons:
            self.log.error("有课程入队后均未能确认选上，未达到目标数量 %d。", self.target_count)
            self.log.error("说明：金智 /add 只入队，最终结果以教务系统「已选课程」为准。")
            self.log.error("处理建议：稍后登录选课系统人工核对；若未选上，"
                           "可更新登录令牌（token）后重新运行本脚本。")
            code = 5
        else:
            self.log.error("已达最大尝试次数，未达到目标数量 %d，脚本退出。",
                           self.target_count)
            self.log.error("处理建议：请检查上方日志中的原因提示，"
                           "必要时更新登录令牌（token）或课程配置后重新运行。")
            code = 2
        self._finish(code)

    # ---------------------- 抢课循环细节 ----------------------

    def process_deadlines(self, confirm_timeout, max_unconfirmed):
        """处理每门课程各自的「入队待确认」超时与最后一次复查超时。"""
        now = time.time()
        for c in self.courses:
            if c.state == "pending" and now >= c.pending_deadline:
                c.unconfirmed += 1
                if c.unconfirmed >= max_unconfirmed:
                    # 连续 max_unconfirmed 次未确认时，先做一次更长（4 倍超时）的最终复查，仍确认不到才放弃
                    c.state = "final_check"
                    c.pending_deadline = now + confirm_timeout * 4
                    c.last_status = "入队未确认，最终复查中"
                    self.log.warning("[%s] 入队后 %s 秒未在已选列表确认到（第 %s/%s 次），"
                                     "做最后一次复查（最长 %s 秒）…",
                                     c.display_name, _fmt_num(confirm_timeout), c.unconfirmed,
                                     max_unconfirmed, _fmt_num(confirm_timeout * 4))
                else:
                    c.state = "active"
                    c.target_cache = None   # 下轮强制重新获取最新 secretVal 再提交
                    c.last_status = "入队未确认，继续重试"
                    self.log.warning("[%s] 入队后 %s 秒未在已选列表确认到（第 %s/%s 次），"
                                     "继续复查重试…", c.display_name,
                                     _fmt_num(confirm_timeout), c.unconfirmed,
                                     max_unconfirmed)
            elif c.state == "final_check" and now >= c.pending_deadline:
                c.state = "failed"
                c.fail_reason = "unconfirmed"
                c.last_status = "入队后始终未确认选上"
                self.log.error("[%s] 连续 %s 次入队均未能确认选上，放弃该课程。",
                               c.display_name, c.unconfirmed)
                self.log.error("说明：金智 /add 只入队，最终结果以教务系统「已选课程」为准。")
                self.log.error("处理建议：稍后登录选课系统人工核对；若未选上，"
                               "可更新登录令牌（token）后重新运行本脚本。")

    def _attempt_course(self, course, refresh_every, confirm_timeout):
        """对一门课程执行一次尝试：刷新 secretVal（按需）→ 提交 → 按结果更新状态。"""
        tag = "[{}] 第 {} 次".format(course.display_name, course.attempts)
        course.auth_code = None

        # 定期刷新课程信息（secretVal 会变，必须用最新的）
        if course.target_cache is None or \
                (course.attempts - course.last_refresh_attempt) >= refresh_every:
            target, code = self.fetch_target(course)
            if _is_login_failure(code):
                self._handle_auth_retry(course, code, tag)
                return
            if target and target.get("JXBID") and target.get("secretVal"):
                course.target_cache = target
                course.last_refresh_attempt = course.attempts
                course.list_fail_streak = 0   # 获取成功，重置连续失败计数
                course.list_fail_started = None
                new_name = target.get("name") or ""
                if new_name:
                    course.name = new_name
                    # 启动时未取到课程名的情况下，本次匹配到的名称也用于后续日志
                    tag = "[{}] 第 {} 次".format(course.display_name, course.attempts)
                if course.last_target_id != target["JXBID"]:
                    self.log.info("[%s] 已匹配教学班：%s。",
                                  course.display_name, target["JXBID"])
                    course.last_target_id = target["JXBID"]
            else:
                course.target_cache = None
                was_first = course.list_fail_streak == 0
                if was_first:
                    course.list_fail_started = time.time()
                course.list_fail_streak += 1
                if target is not None:
                    # 匹配到了目标但缺少 JXBID/secretVal
                    course.last_status = "教学班信息不完整（缺少 JXBID 或 secretVal）"
                    if was_first and not course.preflight_warned:
                        self.log.warning("[%s] 获取到的教学班信息不完整"
                                         "（缺少 JXBID 或 secretVal），稍后重试。",
                                         course.display_name)
                fail_seconds = time.time() - (course.list_fail_started or time.time())
                if (course.list_fail_streak >= LIST_FAIL_LIMIT and
                        fail_seconds >= LIST_FAIL_MIN_SECONDS):
                    course.state = "failed"
                    course.fail_reason = "list"
                    course.last_status = "连续 {} 次且持续 {} 秒无法获取课程列表或未匹配到教学班".format(
                        course.list_fail_streak, _fmt_num(LIST_FAIL_MIN_SECONDS))
                    self.log.error("[%s] 连续 %s 次且持续 %s 秒无法获取课程列表或未匹配到教学班，"
                                   "放弃该课程。",
                                   course.display_name, course.list_fail_streak,
                                   _fmt_num(LIST_FAIL_MIN_SECONDS))
                    self.log.error("可能原因：登录令牌（token）已失效、网络异常，"
                                   "或 KCH、KXH、教学班类型配置有误。")
                    self.log.error("处理建议：重新登录选课系统获取新的登录令牌（token），"
                                   "并核对 config.toml 中的 KCH/KXH 与选课页一致。")
                return

        target = course.target_cache
        r = self.submit(course, target["JXBID"], target["secretVal"])
        code = r.get("code")
        msg = r.get("msg") or ""

        # code=301：服务器要求二次确认（如超容量/跨年级等），自动携带 isConfirm=1
        # 重新提交，重新提交结果与首次提交共用下方 code==200 的确认逻辑
        if code == 301:
            key = ("confirm301", msg)
            if key not in course.logged_events:
                self.log.info("%s：服务器要求确认（%s），"
                              "自动携带 isConfirm=1 重新提交…",
                              tag, self._short_msg(msg) or "无")
                course.logged_events.add(key)
            course.last_status = "服务器要求二次确认，正在重新提交"
            r2 = self.submit(course, target["JXBID"],
                             target["secretVal"], is_confirm=True)
            code, msg = r2.get("code"), (r2.get("msg") or "")

        # 提交返回 200 仅代表请求进入选课队列，真正选上以「已选课程」
        # 列表为准。因此入队后进入待确认状态；确认不到不判成功、不退出，
        # 而是继续复查已选列表并重新提交，避免把「进入队列」误判为「选上」。
        if code == 200:
            course.state = "pending"
            course.pending_deadline = time.time() + confirm_timeout
            course.last_status = "已入队，等待确认"
            self.log.info("%s：提交返回 200，已进入选课队列（教学班 %s）。",
                          tag, target["JXBID"])
            self.log.info("[%s] 等待确认：最长 %s 秒内在已选列表复查…",
                          course.display_name, _fmt_num(confirm_timeout))
            return

        # 登录状态失效（401/402/403，或 -3 返回非JSON疑似登录页）：不立即退出，按重试次数继续尝试
        if _is_login_failure(code):
            self._handle_auth_retry(course, code, tag)
            return

        # 选课尚未开始：服务器会返回「本轮次选课暂未开始」，属正常现象
        if code == 500 and ("未开始" in msg or "暂未" in msg):
            key = ("not_started",)
            course.last_status = "选课尚未开始，继续试探"
            if key not in course.logged_events:
                self.log.info("%s：选课尚未开始（服务器返回：%s），继续试探…",
                              tag, self._short_msg(msg) or "无")
                course.logged_events.add(key)
        # 其他失败：仅在失败结果变化时打印一次，重复结果不再逐次打印
        else:
            key = ("submit_fail", code, msg)
            short = self._short_msg(msg)
            if code < 0:
                reason = _error_desc(code)
                course.last_status = "提交未成功（{}）".format(reason)
            else:
                course.last_status = "提交未成功（code={}）".format(code)
                if short:
                    course.last_status += "：{}".format(short)
            if key not in course.logged_events:
                if code < 0:
                    detail = short or _error_desc(code)
                    self.log.warning("%s：提交未成功：%s。", tag, detail)
                else:
                    detail = "code={}，msg={}".format(code, short or "无")
                    self.log.warning("%s：提交未成功（%s）。", tag, detail)
                course.logged_events.add(key)

    # ---------------------- 主流程 ----------------------

    def run(self):
        rt = self.runtime
        grab_dt = rt["grab_dt"]
        end_dt = rt["end_dt"]
        pre_start = rt["pre_start"]
        interval = rt["interval"]
        max_attempts = rt["max_attempts"]
        refresh_every = rt["refresh_every"]
        confirm_timeout = rt["confirm_timeout"]
        max_unconfirmed = rt["max_unconfirmed"]

        if interval < 0.3:
            self.log.warning("retry_interval=%s 秒偏小，建议不要设置过低，以免触发风控。",
                             _fmt_num(interval))

        # 1. 网络检查 + 服务器时间校准
        self.calibrate_time()

        # 2. 启动预检：验证登录状态和课程列表、逐门课程匹配目标教学班并获取课程名称
        #    （登录失效或列表持续失败会在等待开抢前明确报错退出；课程尚未挂出则提示并继续）
        self._preflight_courses()

        # 打印本次任务概要
        self.log.info("-" * 60)
        self.log.info("抢课目标：共配置 %d 门课程，目标抢到 %d 门（达到即自动退出）。",
                      len(self.courses), self.target_count)
        for idx, c in enumerate(self.courses, 1):
            self.log.info("  %d. [%s] 类型=%s 校区=%s 优先级=%s。",
                          idx, c.display_name,
                          c.clazz_type, c.campus, c.priority)
        self.log.info("抢课时间：%s（提前 %s 秒开始试探）。",
                      grab_dt.strftime("%Y-%m-%d %H:%M:%S"), _fmt_num(pre_start))
        self.log.info("重试间隔：%s 秒；每门课程最大尝试：%s 次。",
                      _fmt_num(interval), max_attempts)
        self.log.info("入队确认：提交后等待 %s 秒复查已选列表，连续 %s 次未确认则放弃该课程。",
                      _fmt_num(confirm_timeout), max_unconfirmed)
        self.log.info("-" * 60)

        # 3. 启动预检已选课程列表：先查一次，已在列表中的目标课程直接计入已抢到数量，
        #    若一开始就已达到目标数量则无需等待开抢时间即可退出；查询失败会重试
        self.log.info("检查已选课程列表…")
        self._preflight_selected()

        # 4. 等待到开抢前 pre_start 秒（此阶段只打印倒计时，不发请求）
        last_print = -1
        last_cal = time.time()   # 上次时间校准时刻（用于长时间等待期间重校准）
        while True:
            now_server = self.server_now()
            remain = (grab_dt - now_server).total_seconds()
            if remain <= pre_start:
                break
            if now_server >= end_dt:
                self.log.warning("已到截止时间 %s，仍未达到目标数量，脚本退出。",
                                 end_dt.strftime("%Y-%m-%d %H:%M:%S"))
                self._finish(2)
            # 长时间挂机等待时本地时钟可能漂移，每 5 分钟重新校准一次；
            # 仅在距开抢还有 60 秒以上时执行，避免影响最后的开抢时机
            if remain > 60 and time.time() - last_cal >= TIME_RECALIBRATE_INTERVAL:
                self.try_recalibrate()
                last_cal = time.time()
            # 控制倒计时打印频率：60 秒以上每 30 秒打一次，60 秒内每 1 秒一次
            if remain >= 60:
                print_interval = 30
            else:
                print_interval = 1
            bucket = int(remain) // print_interval
            if bucket != last_print:
                self.log.info("距离开抢还有 %s 秒（按服务器时间）。",
                              max(0, int(remain)))
                last_print = bucket
            time.sleep(1)

        self.log.info("进入抢课阶段，时间：%s。",
                      self.server_now().strftime("%Y-%m-%d %H:%M:%S"))

        # 5. 抢课循环（每轮 = 按优先级对所有可尝试课程各尝试一次）
        cycle = 0
        while True:
            cycle += 1
            cycle_start = time.time()

            # 5.1 有处于待确认/最终复查或曾入队未确认的课程时，轮询一次已选列表；
            #     进入抢课阶段的第一轮也查一次
            need_poll = any(
                c.state in ("pending", "final_check") or
                (c.state == "active" and c.unconfirmed > 0)
                for c in self.courses)
            if cycle == 1 or need_poll:
                poll_result = self.poll_selected()
                if poll_result is not None:
                    # 只有查询成功才推进确认超时，避免把查询失败误判成「未确认选上」
                    self.process_deadlines(confirm_timeout, max_unconfirmed)
                elif self._poll_failure_exhausted():
                    self._exit_poll_failure()
            else:
                self.process_deadlines(confirm_timeout, max_unconfirmed)

            # 5.3 放弃时间检查（放在复查之后，给最后一次确认留出机会）
            if self.server_now() >= end_dt:
                self.log.warning("已到截止时间 %s，仍未达到目标数量，脚本退出。",
                                 end_dt.strftime("%Y-%m-%d %H:%M:%S"))
                self.log.warning("若已开抢仍一直失败，请查看上方日志中的原因提示。")
                self._finish(2)

            # 5.4 按优先级依次尝试尚未抢到的课程。
            #     已抢到 / 待确认 / 最终复查中的课程占用「目标名额」，
            #     名额占满后本轮不再尝试更低优先级的课程，避免抢超目标数量
            for c in self.courses:
                if self.occupied_slots() >= self.target_count:
                    break
                if c.state in ("grabbed", "failed", "pending", "final_check"):
                    continue
                if c.attempts >= max_attempts:
                    c.state = "failed"
                    if c.auth_code is not None:
                        auth_text = _auth_code_text(c.auth_code)
                        c.fail_reason = "auth"
                        c.last_status = "已达最大尝试次数，仍登录状态失效（{}）".format(auth_text)
                        self.log.error("[%s] 已达最大尝试次数 %s，仍登录状态失效（%s），放弃该课程。",
                                       c.display_name, max_attempts, auth_text)
                    else:
                        c.fail_reason = "max_attempts"
                        c.last_status = "已达最大尝试次数"
                        self.log.error("[%s] 已达最大尝试次数 %s，放弃该课程。",
                                       c.display_name, max_attempts)
                    continue
                c.attempts += 1
                self._attempt_course(c, refresh_every, confirm_timeout)

            # 5.5 所有课程都已结束且未达目标 -> 汇总退出
            if not any(c.state in ("active", "pending", "final_check")
                       for c in self.courses):
                self._finish_by_failures()

            # 5.6 控制节奏：每轮之间间隔 retry_interval
            elapsed = time.time() - cycle_start
            if elapsed < interval:
                time.sleep(interval - elapsed)


# ----------------------------------------------------------------
# 程序入口
# ----------------------------------------------------------------
def main():
    parser = argparse.ArgumentParser(description="选课系统抢课脚本")
    parser.add_argument("-c", "--config", default=CONFIG_PATH,
                        help="配置文件路径（默认: config.toml）")
    parser.add_argument("-t", "--time", dest="grab_time", default=None,
                        help="临时覆盖抢课时间，格式 YYYY-MM-DD HH:MM:SS（用于测试）")
    args = parser.parse_args()

    # 读取配置（TOML 格式，格式错误会提示后退出）
    cfg = load_config(args.config)

    # 命令行参数可临时覆盖抢课时间（如测试用）
    if args.grab_time:
        cfg["grab_time"] = args.grab_time

    # 必填项校验
    required = ["base_url", "token", "batch_id", "grab_time"]
    missing = [k for k in required if not cfg.get(k)]
    if missing:
        print("[配置错误] config.toml 缺少必填项：{}。".format("、".join(missing)))
        print("          请参照 README.md 和 config.toml 中的注释补齐。")
        sys.exit(1)
    for key in ("base_url", "token", "batch_id"):
        value = cfg.get(key)
        if not isinstance(value, str) or not value.strip():
            _config_error("{} 必须是非空字符串。".format(key))
        if "\r" in value or "\n" in value:
            _config_error("{} 不能包含换行符。".format(key))
    base_url = cfg["base_url"].strip().rstrip("/")
    if any(ch.isspace() for ch in base_url):
        _config_error("base_url 格式错误：不能包含空白字符。")
    try:
        base_parts = urllib.parse.urlsplit(base_url)
        base_host = base_parts.hostname
        _ = base_parts.port  # 无端口时返回 None；端口非法时抛出 ValueError
    except ValueError:
        _config_error("base_url 格式错误：应为 http:// 或 https:// 开头的完整地址。")
    if base_parts.scheme not in ("http", "https") or not base_host:
        _config_error("base_url 格式错误：应为 http:// 或 https:// 开头的完整地址。")
    cfg["base_url"] = base_url
    cfg["token"] = cfg["token"].strip()
    cfg["batch_id"] = cfg["batch_id"].strip()

    # 解析并校验课程配置
    courses = build_course_tasks(cfg)

    # 目标抢到的课程数量：默认等于配置的课程数
    raw_target = cfg.get("target_count", len(courses))
    try:
        target_count = int(raw_target)
    except (TypeError, ValueError, OverflowError):
        _config_error("target_count 必须是正整数。")
        return
    if target_count < 1:
        _config_error("target_count 必须 >= 1。")
    if target_count > len(courses):
        print("[配置提示] target_count={} 大于已配置的课程数 {}，已按 {} 执行。".format(
            target_count, len(courses), len(courses)))
        target_count = len(courses)

    # 时间/频率配置同样在日志系统初始化之前校验，保证所有配置错误统一为
    # 无时间戳的 [配置错误] 输出，不会出现两套错误格式
    runtime = parse_runtime_config(cfg)

    # 初始化日志并启动
    logger, log_file = setup_logger()
    logger.info("日志文件：%s", log_file)
    try:
        Grabber(cfg, logger, courses, target_count, runtime).run()
    except KeyboardInterrupt:
        logger.warning("收到中断信号（Ctrl+C），脚本退出。")
        sys.exit(130)


if __name__ == "__main__":
    main()
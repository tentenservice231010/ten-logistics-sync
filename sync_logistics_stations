#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
拾物電商營運後台 - 全台 4 大物流站點自動爬蟲與雲端同步腳本 (嚴格清洗版)
支援通路：新竹貨運、嘉里大榮、黑貓宅急便、台灣宅配通

功能：
1. 支援 <table>、<ul><li>、<div> 格線與純文字 4 重解析，含自動翻頁與二層下拉選單巡覽
2. 嚴格過濾頁尾標語、無地址資料與「其他地區」，並防止跨縣市重複寫入
3. 強制輸出 UTF-8 BOM 編碼之「物流站點.csv」於腳本同資料夾（每完成一家即時存檔）
4. 若提供 GAS_WEBAPP_URL 與 STOREFRONT_API_KEY，直接安全寫入《彙整表》「物流站點」分頁
"""

import argparse
import csv
import json
import os
import re
import sys
import time
from datetime import datetime
from typing import Dict, List, Optional, Tuple

import requests
from bs4 import BeautifulSoup
from playwright.sync_api import Frame, Page, TimeoutError as PlaywrightTimeout, sync_playwright

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CSV_PATH = os.path.join(SCRIPT_DIR, "物流站點.csv")

# =========================================================
# 台灣縣市正規化、行政區反查與共用清洗工具
# =========================================================

TAIWAN_CITIES = [
    "基隆市", "台北市", "新北市", "桃園市", "新竹市", "新竹縣", "苗栗縣",
    "台中市", "彰化縣", "南投縣", "雲林縣", "嘉義市", "嘉義縣",
    "台南市", "高雄市", "屏東縣", "宜蘭縣", "花蓮縣", "台東縣",
    "澎湖縣", "金門縣", "連江縣",
]
TAIWAN_CITY_SET = set(TAIWAN_CITIES)

CITY_PATTERN = re.compile(
    r"(基隆市|[台臺]北市|新北市|桃園市|新竹[市縣]|苗栗縣|[台臺]中市|彰化縣|南投縣|"
    r"雲林縣|嘉義[市縣]|[台臺]南市|高雄市|屏東縣|宜蘭縣|花蓮縣|[台臺]東縣|"
    r"澎湖縣|金門縣|連江縣)"
)

# 全台唯一行政區／鄉鎮市對照表（不會跨縣市撞名，優先於下拉選單 default_city 判定）
UNIQUE_DISTRICT_TO_CITY = {
    # 基隆市
    "七堵區": "基隆市", "暖暖區": "基隆市", "仁愛區": "基隆市", "安樂區": "基隆市",
    # 台北市
    "內湖區": "台北市", "南港區": "台北市", "松山區": "台北市", "士林區": "台北市",
    "北投區": "台北市", "文山區": "台北市", "萬華區": "台北市", "大同區": "台北市",
    # 新北市
    "板橋區": "新北市", "三重區": "新北市", "中和區": "新北市", "永和區": "新北市", "新莊區": "新北市",
    "新店區": "新北市", "土城區": "新北市", "蘆洲區": "新北市", "汐止區": "新北市", "樹林區": "新北市",
    "鶯歌區": "新北市", "三峽區": "新北市", "淡水區": "新北市", "瑞芳區": "新北市", "五股區": "新北市",
    "泰山區": "新北市", "林口區": "新北市", "深坑區": "新北市", "八里區": "新北市", "金山區": "新北市",
    # 桃園市
    "中壢區": "桃園市", "平鎮區": "桃園市", "龍潭區": "桃園市", "楊梅區": "桃園市", "新屋區": "桃園市",
    "觀音區": "桃園市", "桃園區": "桃園市", "龜山區": "桃園市", "八德區": "桃園市", "大溪區": "桃園市",
    "大園區": "桃園市", "蘆竹區": "桃園市",
    # 新竹縣 / 苗栗縣
    "竹北市": "新竹縣", "湖口鄉": "新竹縣", "新豐鄉": "新竹縣", "竹東鎮": "新竹縣", "新埔鎮": "新竹縣",
    "頭份市": "苗栗縣", "竹南鎮": "苗栗縣", "苗栗市": "苗栗縣", "苑裡鎮": "苗栗縣", "通霄鎮": "苗栗縣",
    # 台中市
    "西屯區": "台中市", "南屯區": "台中市", "北屯區": "台中市", "豐原區": "台中市", "大里區": "台中市",
    "太平區": "台中市", "清水區": "台中市", "沙鹿區": "台中市", "大甲區": "台中市", "烏日區": "台中市",
    "潭子區": "台中市", "大雅區": "台中市", "神岡區": "台中市", "霧峰區": "台中市", "龍井區": "台中市",
    "梧棲區": "台中市", "后里區": "台中市",
    # 彰化 / 南投 / 雲林 / 嘉義
    "彰化市": "彰化縣", "員林市": "彰化縣", "鹿港鎮": "彰化縣", "和美鎮": "彰化縣", "溪湖鎮": "彰化縣",
    "田中鎮": "彰化縣", "北斗鎮": "彰化縣", "南投市": "南投縣", "草屯鎮": "南投縣", "埔里鎮": "南投縣",
    "竹山鎮": "南投縣", "斗六市": "雲林縣", "虎尾鎮": "雲林縣", "斗南鎮": "雲林縣", "西螺鎮": "雲林縣",
    "北港鎮": "雲林縣", "民雄鄉": "嘉義縣", "朴子市": "嘉義縣", "太保市": "嘉義縣", "水上鄉": "嘉義縣",
    # 台南市
    "永康區": "台南市", "安南區": "台南市", "新營區": "台南市", "仁德區": "台南市", "歸仁區": "台南市",
    "善化區": "台南市", "新市區": "台南市", "麻豆區": "台南市", "佳里區": "台南市", "安平區": "台南市",
    # 高雄市
    "鳳山區": "高雄市", "三民區": "高雄市", "左營區": "高雄市", "楠梓區": "高雄市", "小港區": "高雄市",
    "苓雅區": "高雄市", "前鎮區": "高雄市", "鼓山區": "高雄市", "岡山區": "高雄市", "仁武區": "高雄市",
    "大寮區": "高雄市", "路竹區": "高雄市", "林園區": "高雄市", "鳥松區": "高雄市", "大社區": "高雄市",
    "大樹區": "高雄市", "旗山區": "高雄市", "美濃區": "高雄市", "橋頭區": "高雄市", "燕巢區": "高雄市",
    # 屏東 / 宜花東 / 離島
    "屏東市": "屏東縣", "潮州鎮": "屏東縣", "東港鎮": "屏東縣", "恆春鎮": "屏東縣", "內埔鄉": "屏東縣",
    "羅東鎮": "宜蘭縣", "宜蘭市": "宜蘭縣", "蘇澳鎮": "宜蘭縣", "頭城鎮": "宜蘭縣", "礁溪鄉": "宜蘭縣",
    "花蓮市": "花蓮縣", "吉安鄉": "花蓮縣", "玉里鎮": "花蓮縣", "台東市": "台東縣", "臺東市": "台東縣",
    "馬公市": "澎湖縣", "金城鎮": "金門縣", "金寧鄉": "金門縣", "金湖鎮": "金門縣", "南竿鄉": "連江縣",
}

# 可能跨縣市撞名的行政區（僅在 raw_city 無縣市時才當備援）
AMBIGUOUS_DISTRICT_TO_CITY = {
    "中山區": "台北市",
    "信義區": "台北市",
    "中正區": "台北市",
    "大安區": "台北市",
}

STATION_CITY_HINTS = [
    ("基隆", "基隆市"), ("八堵", "基隆市"), ("台北", "台北市"), ("臺北", "台北市"),
    ("新北", "新北市"), ("汐止", "新北市"), ("中和", "新北市"), ("蘆洲", "新北市"),
    ("八里", "新北市"), ("板橋", "新北市"), ("新莊", "新北市"), ("三重", "新北市"),
    ("桃園", "桃園市"), ("中壢", "桃園市"), ("新竹", "新竹市"), ("竹北", "新竹縣"),
    ("苗栗", "苗栗縣"), ("台中", "台中市"), ("臺中", "台中市"), ("豐原", "台中市"),
    ("彰化", "彰化縣"), ("員林", "彰化縣"), ("南投", "南投縣"), ("雲林", "雲林縣"),
    ("斗六", "雲林縣"), ("嘉義", "嘉義市"), ("台南", "台南市"), ("臺南", "台南市"),
    ("高雄", "高雄市"), ("鳳山", "高雄市"), ("岡山", "高雄市"), ("屏東", "屏東縣"),
    ("宜蘭", "宜蘭縣"), ("羅東", "宜蘭縣"), ("花蓮", "花蓮縣"), ("台東", "台東縣"),
    ("臺東", "台東縣"), ("澎湖", "澎湖縣"), ("金門", "金門縣"), ("馬祖", "連江縣"),
]

PHONE_PATTERN = re.compile(
    r"(?:\(\d{2,4}\)\s*\d{3,4}[-\s]*\d{3,4}|\d{2,4}\s*-\s*\d{3,4}[-\s]*\d{3,4}|0800[-\s]*\d{3}[-\s]*\d{3}|412[-\s]*\d{4})(?:\s*(?:#|轉|分機)\s*\d+)?"
)

ADDR_PATTERN = re.compile(
    r"(?:\d{3,6}\s*)?(?:基隆市|[台臺]北市|新北市|桃園市|新竹[市縣]|苗栗縣|[台臺]中市|彰化縣|南投縣|"
    r"雲林縣|嘉義[市縣]|[台臺]南市|高雄市|屏東縣|宜蘭縣|花蓮縣|[台臺]東縣|澎湖縣|金門縣|連江縣)"
    r"[^\n\r\t]{4,60}"
)

ROAD_HINTS = ("路", "街", "道", "段", "巷", "號", "村", "里")
STATION_HINTS = ("營業所", "衛星所", "營業站", "集配站", "集貨站", "服務中心", "轉運", "寄取站", "物流中心")
BAD_STATION_WORDS = (
    "營業所名稱", "據點名稱", "站所名稱", "營業據點", "聯絡電話", "代表號",
    "區域", "地區", "地址", "查詢", "最前頁", "上一頁", "下一頁", "最末頁",
    "時刻用心", "準時配達", "客服專線", "客服中心", "總公司", "版權所有", "隱私權",
)

DEFAULT_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)


def clean_text(val: str) -> str:
    return re.sub(r"\s+", " ", str(val or "")).strip()


def normalize_city(raw_city: str, fallback_addr: str = "", station_name: str = "") -> str:
    # 1. 地址本身若有明確台灣縣市，直接採用（最準確）
    m_addr = CITY_PATTERN.search(str(fallback_addr or ""))
    if m_addr:
        return m_addr.group(1).replace("臺", "台")

    # 2. 地址若省略縣市但含全台唯一鄉鎮市區（例：「屏東市糖工路10號」-> 屏東縣），優先鎖定，避免被選單 default_city 誤覆蓋
    addr_s = clean_text(fallback_addr)
    for dist, city in UNIQUE_DISTRICT_TO_CITY.items():
        if dist in addr_s:
            return city

    # 3. 其次採用明確傳入的縣市欄或下拉選單縣市
    m_raw = CITY_PATTERN.search(str(raw_city or ""))
    if m_raw:
        return m_raw.group(1).replace("臺", "台")

    # 4. 撞名行政區備援
    for dist, city in AMBIGUOUS_DISTRICT_TO_CITY.items():
        if dist in addr_s:
            return city

    # 5. 最後從站所名稱推斷
    st_s = clean_text(station_name)
    for kw, city in STATION_CITY_HINTS:
        if kw in st_s:
            return city

    return ""


def normalize_phone(raw_phone: str) -> str:
    s = clean_text(raw_phone)
    s = re.sub(r"^(?:電話|聯絡電話|服務電話|代表號|TEL|Tel|tel)[:：\s]*", "", s)
    s = s.replace("（", "(").replace("）", ")").replace("－", "-").replace("—", "-")
    m = PHONE_PATTERN.search(s)
    if m:
        p = re.sub(r"\s+", "-", m.group(0).strip())
        p = re.sub(r"-{2,}", "-", p)
        p = p.replace(")-", ")")
        return p
    return s


def normalize_address(raw_addr: str, city_hint: str = "") -> str:
    s = clean_text(raw_addr)
    s = re.sub(r"^(?:地址|營業所地址|據點地址|站所地址)[:：\s]*", "", s)
    s = re.sub(r"^\d{3,6}\s*", "", s)
    s = re.sub(r"\s*(?:地圖|查看地圖|Google\s*Map|導航).*$", "", s, flags=re.IGNORECASE)
    s = s.strip(" ,;；，")
    s = s.replace("臺", "台")
    s = re.sub(r"^([\u4e00-\u9fff]{2,3}[市縣])\1+", r"\1", s)
    if s and city_hint and city_hint in TAIWAN_CITY_SET and not CITY_PATTERN.search(s):
        s = city_hint + s
    return s


def looks_like_address(s: str) -> bool:
    if not s or len(s) < 5:
        return False
    return any(k in s for k in ROAD_HINTS) and (
        bool(CITY_PATTERN.search(s))
        or any(d in s for d in UNIQUE_DISTRICT_TO_CITY)
        or any(d in s for d in AMBIGUOUS_DISTRICT_TO_CITY)
        or ("區" in s or "鎮" in s or "鄉" in s or "市" in s)
    )


def is_valid_station_record(rec: Dict[str, str]) -> bool:
    """嚴格過濾：必須有有效站名、屬於台灣 22 縣市、且具備真實街道地址（排除頁尾標語與無地址項目）"""
    carrier = clean_text(rec.get("carrier", ""))
    city = clean_text(rec.get("city", ""))
    station = clean_text(rec.get("station", ""))
    addr = clean_text(rec.get("address", ""))

    if not carrier or not station:
        return False
    if city not in TAIWAN_CITY_SET:
        return False
    if len(station) < 2 or len(station) > 32:
        return False
    if any(bad in station for bad in BAD_STATION_WORDS):
        return False
    if not addr or len(addr) < 6 or not looks_like_address(addr):
        return False
    return True


def parse_cell_row(
    cells: List[str],
    carrier: str,
    default_city: str = "",
    col_map: Optional[Dict[str, int]] = None,
) -> Optional[Dict[str, str]]:
    cells = [clean_text(c) for c in cells]
    if len([c for c in cells if c]) < 2:
        return None

    col_map = col_map or {}
    row_city = cells[col_map["city"]] if 0 <= col_map.get("city", -1) < len(cells) else default_city
    station = cells[col_map["name"]] if 0 <= col_map.get("name", -1) < len(cells) else ""
    phone = cells[col_map["phone"]] if 0 <= col_map.get("phone", -1) < len(cells) else ""
    addr = cells[col_map["addr"]] if 0 <= col_map.get("addr", -1) < len(cells) else ""

    if not row_city:
        for c in cells:
            if CITY_PATTERN.fullmatch(c.strip()):
                row_city = c.strip()
                break
    if not addr:
        for c in cells:
            if looks_like_address(c):
                addr = c
                break
    if not phone:
        for c in cells:
            if c != addr and PHONE_PATTERN.search(c):
                phone = c
                break
    if not station:
        for c in cells:
            if c and c != addr and c != phone and c != row_city and not c.isdigit():
                if len(c) <= 28 and c not in ("北部", "中部", "南部", "東部", "外島", "離島", "全部"):
                    if not any(bad in c for bad in BAD_STATION_WORDS):
                        station = c
                        break

    station = re.sub(r"^(?:站所|營業所|營業據點|據點)[:：\s]*", "", clean_text(station))
    city = normalize_city(row_city, addr, station)
    addr = normalize_address(addr, city_hint=city)
    phone = normalize_phone(phone)

    rec = {
        "carrier": carrier,
        "city": city,
        "station": station,
        "phone": phone,
        "address": addr,
    }
    return rec if is_valid_station_record(rec) else None


def extract_rows_from_html_tables(
    html: str, carrier: str, default_city: str = ""
) -> List[Dict[str, str]]:
    soup = BeautifulSoup(html, "html.parser")
    results: List[Dict[str, str]] = []

    for table in soup.find_all("table"):
        trs = table.find_all("tr")
        if len(trs) < 2:
            continue

        header_cells = [clean_text(c.get_text(" ", strip=True)) for c in trs[0].find_all(["th", "td"])]
        col_map = {"city": -1, "name": -1, "phone": -1, "addr": -1}
        for idx, h in enumerate(header_cells):
            if col_map["city"] == -1 and any(k in h for k in ("縣市", "城市", "地區")):
                col_map["city"] = idx
            elif col_map["name"] == -1 and any(k in h for k in ("站所", "營業所", "據點", "站名", "名稱", "單位")):
                col_map["name"] = idx
            elif col_map["phone"] == -1 and any(k in h for k in ("電話", "代表號", "聯絡", "TEL", "專線")):
                col_map["phone"] = idx
            elif col_map["addr"] == -1 and any(k in h for k in ("地址", "位置")):
                col_map["addr"] = idx

        has_header = any(v != -1 for v in col_map.values())
        start_row = 1 if has_header else 0

        for tr in trs[start_row:]:
            cells = [clean_text(c.get_text(" ", strip=True)) for c in tr.find_all(["td", "th"])]
            rec = parse_cell_row(cells, carrier, default_city=default_city, col_map=col_map if has_header else None)
            if rec:
                results.append(rec)

    return results


def extract_rows_from_lists_and_divs(
    html: str, carrier: str, default_city: str = ""
) -> List[Dict[str, str]]:
    soup = BeautifulSoup(html, "html.parser")
    results: List[Dict[str, str]] = []

    for ul in soup.find_all("ul"):
        lis = ul.find_all("li", recursive=False)
        if 3 <= len(lis) <= 6:
            cells = [clean_text(li.get_text(" ", strip=True)) for li in lis]
            rec = parse_cell_row(cells, carrier, default_city=default_city)
            if rec:
                results.append(rec)

    for div in soup.find_all("div"):
        children = [c for c in div.find_all(recursive=False) if c.name in ("div", "span", "p", "a")]
        if 3 <= len(children) <= 6:
            cells = [clean_text(c.get_text(" ", strip=True)) for c in children]
            joined = " ".join(cells)
            if 10 <= len(joined) <= 220 and (PHONE_PATTERN.search(joined) or looks_like_address(joined)):
                rec = parse_cell_row(cells, carrier, default_city=default_city)
                if rec:
                    results.append(rec)

    return results


def extract_cards_from_text_blocks(
    html: str, carrier: str, default_city: str = ""
) -> List[Dict[str, str]]:
    soup = BeautifulSoup(html, "html.parser")
    results: List[Dict[str, str]] = []
    seen = set()

    for tag in soup.find_all(["li", "div", "article", "section", "tr"]):
        text = tag.get_text("\n", strip=True)
        if not text or len(text) > 450 or len(text) < 12:
            continue
        if len(ADDR_PATTERN.findall(text)) > 1:
            continue

        addr_m = ADDR_PATTERN.search(text)
        phone_m = PHONE_PATTERN.search(text)
        if not addr_m:
            continue

        lines = [clean_text(x) for x in text.splitlines() if clean_text(x)]
        addr = normalize_address(addr_m.group(0))
        phone = normalize_phone(phone_m.group(0)) if phone_m else ""

        station = ""
        for ln in lines:
            if (phone and phone in ln) or (addr and addr in ln):
                continue
            if any(k in ln for k in STATION_HINTS) and len(ln) <= 28:
                station = re.sub(r"^[\*\•\-\d\.\s]+", "", ln)
                break
        if not station and lines:
            cand = re.sub(r"^[\*\•\-\d\.\s]+", "", lines[0])
            if 2 <= len(cand) <= 22 and not PHONE_PATTERN.search(cand) and not looks_like_address(cand):
                if not any(bad in cand for bad in BAD_STATION_WORDS):
                    station = cand

        city = normalize_city(default_city, addr, station)
        addr = normalize_address(addr, city_hint=city)

        rec = {
            "carrier": carrier,
            "city": city,
            "station": station,
            "phone": phone,
            "address": addr,
        }
        if is_valid_station_record(rec):
            key = (carrier, city, station)
            if key not in seen:
                seen.add(key)
                results.append(rec)

    return results


def extract_all_from_html(html: str, carrier: str, default_city: str = "") -> List[Dict[str, str]]:
    rows = extract_rows_from_html_tables(html, carrier, default_city=default_city)
    if rows:
        return rows
    rows = extract_rows_from_lists_and_divs(html, carrier, default_city=default_city)
    if rows:
        return rows
    return extract_cards_from_text_blocks(html, carrier, default_city=default_city)


def extract_from_rendered_lines(body_text: str, carrier: str, default_city: str = "") -> List[Dict[str, str]]:
    results: List[Dict[str, str]] = []
    lines = [clean_text(ln) for ln in str(body_text or "").splitlines() if clean_text(ln)]

    for raw_ln in str(body_text or "").splitlines():
        parts = [clean_text(p) for p in re.split(r"\t+|\s{2,}", raw_ln) if clean_text(p)]
        if 3 <= len(parts) <= 5:
            rec = parse_cell_row(parts, carrier, default_city=default_city)
            if rec:
                results.append(rec)

    if results:
        return results

    i = 0
    while i < len(lines):
        ln = lines[i]
        is_region_or_city = ln in ("北部", "中部", "南部", "東部", "外島", "離島") or bool(CITY_PATTERN.fullmatch(ln))
        if is_region_or_city and i + 3 < len(lines):
            rec = parse_cell_row(lines[i : i + 4], carrier, default_city=default_city)
            if rec:
                results.append(rec)
                i += 4
                continue
        i += 1

    return results


def deduplicate_stations(stations: List[Dict[str, str]]) -> List[Dict[str, str]]:
    """
    去重與最終品質把關：
    1. 僅保留通過 is_valid_station_record()（台灣 22 縣市＋有效地址＋非頁尾標語）的站點
    2. 若同一 (物流商, 站所名稱) 出現多次，優先保留地址明確含該縣市與有電話者，防止跨縣市污染
    """
    merged: Dict[Tuple[str, str], Dict[str, str]] = {}

    def score_record(r: Dict[str, str]) -> Tuple[int, int, int]:
        city_in_addr = 1 if r["address"].startswith(r["city"]) else 0
        has_phone = 1 if r["phone"] else 0
        return (city_in_addr, has_phone, len(r["address"]))

    for st in stations:
        carrier = clean_text(st.get("carrier", ""))
        station = clean_text(st.get("station", ""))
        raw_addr = st.get("address", "")
        city = normalize_city(st.get("city", ""), raw_addr, station)
        addr = normalize_address(raw_addr, city_hint=city)
        phone = normalize_phone(st.get("phone", ""))

        rec = {
            "carrier": carrier,
            "city": city,
            "station": station,
            "phone": phone,
            "address": addr,
        }
        if not is_valid_station_record(rec):
            continue

        key = (carrier, station)
        prev = merged.get(key)
        if not prev or score_record(rec) > score_record(prev):
            merged[key] = rec

    carrier_order = ["新竹貨運", "嘉里大榮", "黑貓宅急便", "台灣宅配通"]
    return sorted(
        merged.values(),
        key=lambda x: (
            carrier_order.index(x["carrier"]) if x["carrier"] in carrier_order else 99,
            TAIWAN_CITIES.index(x["city"]) if x["city"] in TAIWAN_CITIES else 99,
            x["station"],
        ),
    )


def find_city_select_locator(page: Page):
    selects = page.locator("select")
    count = selects.count()
    for i in range(count):
        sel = selects.nth(i)
        try:
            opts = sel.locator("option").all_inner_texts()
            matched = sum(1 for o in opts if CITY_PATTERN.search(o))
            if matched >= 5:
                return sel
        except Exception:
            continue
    return None


def safe_wait(page: Page, wait_ms: int = 900) -> None:
    try:
        page.wait_for_load_state("networkidle", timeout=6000)
    except PlaywrightTimeout:
        pass
    page.wait_for_timeout(wait_ms)


def click_search_button_if_any(page: Page) -> None:
    for selector in [
        "button:has-text('查詢')",
        "input[type='submit'][value*='查詢']",
        "input[type='button'][value*='查詢']",
        "a:has-text('查詢')",
        "#btnSearch",
    ]:
        try:
            btn = page.locator(selector).first
            if btn.count() > 0 and btn.is_visible():
                btn.click(timeout=3000)
                safe_wait(page, 900)
                return
        except Exception:
            continue


def click_pager_next(target_frame: Frame, next_num: int) -> bool:
    return bool(
        target_frame.evaluate(
            """(nextNum) => {
                const targetStr = String(nextNum);
                const isVisible = (el) => {
                    const r = el.getBoundingClientRect();
                    return r.width > 0 && r.height > 0;
                };
                const isDisabled = (el) => {
                    if (el.disabled) return true;
                    const cls = String(el.className || '').toLowerCase();
                    return cls.includes('disabled') || cls.includes('aspnetdisabled');
                };
                const hasNumericSiblings = (el) => {
                    const box = el.closest('ul, div, tr, nav, td, p');
                    if (!box) return false;
                    const nums = Array.from(box.querySelectorAll('a, button, span, li, input'))
                        .map(n => (n.textContent || n.value || '').trim())
                        .filter(t => /^\\d{1,2}$/.test(t));
                    return new Set(nums).size >= 2;
                };

                const allEls = Array.from(document.querySelectorAll('a, button, input[type="button"], input[type="submit"], li, span'));

                for (const el of allEls) {
                    const txt = (el.textContent || el.value || '').trim();
                    if (txt === targetStr && isVisible(el) && !isDisabled(el) && hasNumericSiblings(el)) {
                        const clickTarget = el.querySelector('a, button') || el;
                        if (!isDisabled(clickTarget)) {
                            clickTarget.click();
                            return true;
                        }
                    }
                }

                for (const el of allEls) {
                    const txt = (el.textContent || el.value || '').trim();
                    if (['下一頁', '下頁', '>', '›', '»', '...'].includes(txt) && isVisible(el) && !isDisabled(el)) {
                        const clickTarget = el.querySelector('a, button') || el;
                        if (!isDisabled(clickTarget) && (clickTarget.tagName === 'A' || clickTarget.tagName === 'BUTTON' || clickTarget.tagName === 'INPUT' || clickTarget.onclick)) {
                            clickTarget.click();
                            return true;
                        }
                    }
                }
                return false;
            }""",
            next_num,
        )
    )


def extract_from_all_frames(page: Page, carrier: str, default_city: str = "") -> Tuple[List[Dict[str, str]], Frame]:
    best_rows: List[Dict[str, str]] = []
    best_frame: Frame = page.main_frame

    for fr in page.frames:
        try:
            html = fr.content()
            rows = extract_all_from_html(html, carrier, default_city=default_city)
            if not rows:
                body_txt = fr.evaluate("() => document.body ? document.body.innerText : ''")
                rows = extract_from_rendered_lines(body_txt, carrier, default_city=default_city)
            if len(rows) > len(best_rows):
                best_rows = rows
                best_frame = fr
        except Exception:
            continue

    return best_rows, best_frame


def print_zero_rows_diagnostics(page: Page, carrier: str) -> None:
    try:
        title = page.title()
        url = page.url
        body_txt = clean_text(page.inner_text("body"))[:260]
        tbl_cnt = page.locator("table").count()
        ul_cnt = page.locator("ul").count()
        print(f"  [診斷 {carrier}] url={url} | title={title} | tables={tbl_cnt}, uls={ul_cnt}")
        print(f"  [診斷 {carrier}] 文字預覽：{body_txt}")
    except Exception:
        pass


# =========================================================
# 1. 新竹貨運 (HCT) — 營業據點一覽 allocation_list.aspx
# =========================================================

def scrape_hct(page: Page) -> List[Dict[str, str]]:
    carrier = "新竹貨運"
    url = "https://www.hct.com.tw/Allocation/allocation_list.aspx"
    collected: List[Dict[str, str]] = []

    page.goto(url, wait_until="domcontentloaded", timeout=35000)
    try:
        page.wait_for_function(
            "() => document.body && (document.body.innerText.includes('營業所') || document.body.innerText.includes('衛星所'))",
            timeout=15000,
        )
    except PlaywrightTimeout:
        pass
    safe_wait(page, 1200)

    seen_signatures = set()
    for page_num in range(1, 31):
        rows, active_frame = extract_from_all_frames(page, carrier)
        sig = tuple((r["station"], r["phone"]) for r in rows)

        if not rows:
            if page_num == 1:
                print_zero_rows_diagnostics(page, carrier)
            break
        if sig in seen_signatures:
            break

        seen_signatures.add(sig)
        collected.extend(rows)
        print(f"  [{carrier}] 第 {page_num} 頁：取得 {len(rows)} 筆")

        prev_first = sig[0]
        clicked = click_pager_next(active_frame, page_num + 1)
        if not clicked:
            break

        changed = False
        for _ in range(16):
            page.wait_for_timeout(450)
            new_rows, _ = extract_from_all_frames(page, carrier)
            if new_rows and (new_rows[0]["station"], new_rows[0]["phone"]) != prev_first:
                changed = True
                break
        if not changed:
            break

    return deduplicate_stations(collected)


# =========================================================
# 2. 嘉里大榮 (Kerry TJ)
# =========================================================

def scrape_kerrytj(page: Page) -> List[Dict[str, str]]:
    carrier = "嘉里大榮"
    url = "https://www.kerrytj.com/zh/menu/sub/29"
    collected: List[Dict[str, str]] = []

    page.goto(url, wait_until="domcontentloaded", timeout=30000)
    safe_wait(page, 1500)

    html = page.content()
    collected.extend(extract_all_from_html(html, carrier))

    # 若初始頁已列出全台完整站點（>= 50 筆），不必重覆切換縣市選單以免污染
    if len(deduplicate_stations(collected)) < 50:
        city_sel = find_city_select_locator(page)
        if city_sel is not None:
            options = city_sel.locator("option").evaluate_all(
                "els => els.map(e => ({value: e.value, text: (e.textContent || '').trim()}))"
            )
            for opt in options:
                val = opt.get("value", "")
                label = opt.get("text", "")
                if not val or not CITY_PATTERN.search(label):
                    continue
                try:
                    cur_sel = find_city_select_locator(page)
                    if cur_sel is None:
                        break
                    cur_sel.select_option(value=val)
                    safe_wait(page, 800)
                    collected.extend(extract_all_from_html(page.content(), carrier, default_city=label))
                except Exception as e:
                    print(f"  [{carrier}] 區域 {label} 略過：{e}")
        else:
            for city in TAIWAN_CITIES:
                try:
                    tab = page.locator(f"button:has-text('{city}'), a:has-text('{city}'), li:has-text('{city}')").first
                    if tab.count() > 0 and tab.is_visible():
                        tab.click(timeout=2000)
                        safe_wait(page, 500)
                        collected.extend(extract_all_from_html(page.content(), carrier, default_city=city))
                except Exception:
                    continue

    return deduplicate_stations(collected)


# =========================================================
# 3. 黑貓宅急便 (T-Cat) — 支援一／二層下拉選單與分頁
# =========================================================

def find_secondary_select(page: Page, city_sel) -> Optional[object]:
    try:
        city_id = city_sel.get_attribute("id") or ""
        city_name = city_sel.get_attribute("name") or ""
    except Exception:
        city_id = city_name = ""

    selects = page.locator("select")
    count = selects.count()
    for i in range(count):
        sel = selects.nth(i)
        try:
            sid = sel.get_attribute("id") or ""
            sname = sel.get_attribute("name") or ""
            if (city_id and sid == city_id) or (city_name and sname == city_name):
                continue
            if not sel.is_visible():
                continue
            opts = sel.locator("option").all_inner_texts()
            meaningful = [
                o.strip() for o in opts
                if o.strip() and not any(skip in o for skip in ("請選擇", "全部", "繁體", "English", "日本語"))
            ]
            if len(meaningful) >= 1:
                return sel
        except Exception:
            continue
    return None


def scrape_tcat(page: Page) -> List[Dict[str, str]]:
    carrier = "黑貓宅急便"
    url = "https://www.t-cat.com.tw/Inquire/Foothold.aspx"
    collected: List[Dict[str, str]] = []

    page.goto(url, wait_until="domcontentloaded", timeout=30000)
    safe_wait(page, 1500)

    city_sel = find_city_select_locator(page)
    if city_sel is None:
        rows, _ = extract_from_all_frames(page, carrier)
        if not rows:
            print_zero_rows_diagnostics(page, carrier)
        return deduplicate_stations(rows)

    city_options = city_sel.locator("option").evaluate_all(
        "els => els.map(e => ({value: e.value, text: (e.textContent || '').trim()}))"
    )

    for opt in city_options:
        val = opt.get("value", "")
        label = opt.get("text", "")
        if not val or not CITY_PATTERN.search(label):
            continue

        try:
            cur_city_sel = find_city_select_locator(page)
            if cur_city_sel is None:
                break
            cur_city_sel.select_option(value=val)
            safe_wait(page, 900)
            click_search_button_if_any(page)

            city_rows: List[Dict[str, str]] = []
            seen_city_sigs = set()
            for p_idx in range(1, 15):
                rows, fr = extract_from_all_frames(page, carrier, default_city=label)
                sig = tuple((r["station"], r["address"]) for r in rows)
                if rows and sig not in seen_city_sigs:
                    seen_city_sigs.add(sig)
                    city_rows.extend(rows)
                else:
                    break
                if not click_pager_next(fr, p_idx + 1):
                    break
                safe_wait(page, 700)

            cur_city_sel = find_city_select_locator(page)
            sub_sel = find_secondary_select(page, cur_city_sel) if cur_city_sel else None
            if len(deduplicate_stations(city_rows)) <= 1 and sub_sel is not None:
                sub_opts = sub_sel.locator("option").evaluate_all(
                    "els => els.map(e => ({value: e.value, text: (e.textContent || '').trim()}))"
                )
                valid_subs = [
                    so for so in sub_opts
                    if so.get("value") and so.get("text") and not any(k in so["text"] for k in ("請選擇", "全部"))
                ]
                if len(valid_subs) >= 2:
                    print(f"  [{carrier}] {label} 偵測到第 2 層選單（{len(valid_subs)} 項），逐一抓取...")
                    for so in valid_subs:
                        try:
                            c_sel2 = find_city_select_locator(page)
                            s_sel2 = find_secondary_select(page, c_sel2) if c_sel2 else None
                            if s_sel2 is None:
                                break
                            s_sel2.select_option(value=so["value"])
                            safe_wait(page, 750)
                            click_search_button_if_any(page)
                            sub_rows, _ = extract_from_all_frames(page, carrier, default_city=label)
                            city_rows.extend(sub_rows)
                        except Exception:
                            continue

            for r in city_rows:
                if not r["phone"]:
                    r["phone"] = "02-412-8888"

            unique_city = deduplicate_stations(city_rows)
            print(f"  [{carrier}] {label}：取得 {len(unique_city)} 筆")
            collected.extend(unique_city)
        except Exception as e:
            print(f"  [{carrier}] 縣市 {label} 略過：{e}")

    return deduplicate_stations(collected)


# =========================================================
# 4. 台灣宅配通 (E-Can) — 營業所一覽表 search_LocationAllList.aspx
# =========================================================

def scrape_ecan(page: Page) -> List[Dict[str, str]]:
    carrier = "台灣宅配通"
    url = "https://www.e-can.com.tw/search_LocationAllList.aspx"
    collected: List[Dict[str, str]] = []

    page.goto(url, wait_until="domcontentloaded", timeout=30000)
    try:
        page.wait_for_function(
            "() => document.body && document.body.innerText.includes('營業所')",
            timeout=15000,
        )
    except PlaywrightTimeout:
        pass
    safe_wait(page, 1200)

    seen_signatures = set()
    for page_num in range(1, 25):
        rows, active_frame = extract_from_all_frames(page, carrier)
        sig = tuple((r["station"], r["address"]) for r in rows)

        if not rows:
            if page_num == 1:
                print_zero_rows_diagnostics(page, carrier)
            break
        if sig in seen_signatures:
            break

        seen_signatures.add(sig)
        collected.extend(rows)
        print(f"  [{carrier}] 第 {page_num} 頁：取得 {len(rows)} 筆")

        prev_first = sig[0]
        clicked = click_pager_next(active_frame, page_num + 1)
        if not clicked:
            break

        changed = False
        for _ in range(16):
            page.wait_for_timeout(450)
            new_rows, _ = extract_from_all_frames(page, carrier)
            if new_rows and (new_rows[0]["station"], new_rows[0]["address"]) != prev_first:
                changed = True
                break
        if not changed:
            break

    return deduplicate_stations(collected)


# =========================================================
# 匯出 CSV 與推送至 Google Apps Script
# =========================================================

def save_stations_csv(stations: List[Dict[str, str]], output_path: str) -> None:
    abs_path = os.path.abspath(output_path)
    os.makedirs(os.path.dirname(abs_path) or ".", exist_ok=True)
    with open(abs_path, "w", encoding="utf-8-sig", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["物流商", "縣市", "站所名稱", "電話", "地址"])
        for st in stations:
            writer.writerow([
                st["carrier"],
                st["city"],
                st["station"],
                st["phone"],
                st["address"],
            ])
    print(f"💾 已儲存本機 CSV：{abs_path}（共 {len(stations)} 筆）")


def push_to_gas(
    gas_url: str,
    api_key: str,
    stations: List[Dict[str, str]],
    replace_carriers: List[str],
) -> Dict:
    payload = {
        "apiKey": api_key,
        "action": "syncLogisticsStations",
        "data": {
            "stations": stations,
            "replaceCarriers": replace_carriers,
        },
    }
    print(f"☁️ 正在推送 {len(stations)} 個站點至 GAS（更新通路：{', '.join(replace_carriers)}）...")
    resp = requests.post(
        gas_url,
        json=payload,
        headers={"Content-Type": "application/json", "User-Agent": DEFAULT_UA},
        allow_redirects=True,
        timeout=120,
    )
    if resp.status_code != 200:
        raise RuntimeError(f"GAS 回傳異常狀態碼 HTTP {resp.status_code}：{resp.text[:300]}")

    try:
        data = resp.json()
    except Exception as exc:
        raise RuntimeError(
            f"GAS 未回傳 JSON（請確認 GAS_WEBAPP_URL 為 /exec 正式部署網址）：{resp.text[:300]}"
        ) from exc

    if not data.get("ok"):
        raise RuntimeError(f"GAS 寫入失敗：{data.get('error') or data}")
    return data


# =========================================================
# 主程式進入點
# =========================================================

SCRAPER_MAP = {
    "新竹貨運": scrape_hct,
    "嘉里大榮": scrape_kerrytj,
    "黑貓宅急便": scrape_tcat,
    "台灣宅配通": scrape_ecan,
}


def main() -> int:
    parser = argparse.ArgumentParser(description="拾物 ERP 全台物流站點自動爬蟲與同步工具")
    parser.add_argument("--output", default=DEFAULT_CSV_PATH, help="輸出 CSV 路徑（預設為腳本同資料夾下之 物流站點.csv）")
    parser.add_argument("--carriers", default="", help="僅抓取指定通路，逗號分隔（預設全部 4 家）")
    parser.add_argument("--url", default=os.getenv("GAS_WEBAPP_URL", ""), help="GAS Web App /exec 網址")
    parser.add_argument("--api-key", default=os.getenv("STOREFRONT_API_KEY", ""), help="STOREFRONT_API_KEY")
    parser.add_argument("--csv-only", action="store_true", help="僅產生本機 CSV，不推送到 GAS")
    parser.add_argument("--headful", action="store_true", help="開啟瀏覽器視窗模式（本機除錯用）")
    args = parser.parse_args()

    target_carriers = (
        [c.strip() for c in args.carriers.split(",") if c.strip()]
        if args.carriers
        else list(SCRAPER_MAP.keys())
    )

    print(f"🚀 開始抓取全台物流站點（{datetime.now().strftime('%Y-%m-%d %H:%M:%S')}）")
    print(f"🎯 目標通路：{', '.join(target_carriers)}")
    print(f"📁 預計存檔：{os.path.abspath(args.output)}")

    all_stations: List[Dict[str, str]] = []
    succeeded_carriers: List[str] = []

    with sync_playwright() as pw:
        browser = pw.chromium.launch(
            headless=not args.headful,
            args=["--disable-blink-features=AutomationControlled"],
        )
        context = browser.new_context(
            user_agent=DEFAULT_UA,
            locale="zh-TW",
            viewport={"width": 1366, "height": 900},
            ignore_https_errors=True,
        )
        context.add_init_script("Object.defineProperty(navigator, 'webdriver', {get: () => undefined});")
        page = context.new_page()
        page.set_default_timeout(25000)

        for carrier in target_carriers:
            fn = SCRAPER_MAP.get(carrier)
            if not fn:
                print(f"⚠️ 未知物流通路，略過：{carrier}")
                continue
            t0 = time.time()
            print(f"\n🔎 正在抓取【{carrier}】...")
            try:
                rows = fn(page)
                elapsed = time.time() - t0
                if rows:
                    all_stations.extend(rows)
                    succeeded_carriers.append(carrier)
                    print(f"  ✅ 【{carrier}】完成：共 {len(rows)} 個站點（耗時 {elapsed:.1f}s）")
                    save_stations_csv(deduplicate_stations(all_stations), args.output)
                else:
                    print(f"  ⚠️ 【{carrier}】未抓到資料（將保留試算表原有站點，不覆寫）")
            except Exception as exc:
                print(f"  ❌ 【{carrier}】抓取發生異常（將保留試算表原有站點）：{exc}")

        browser.close()

    all_stations = deduplicate_stations(all_stations)
    print("\n" + "=" * 50)
    print(f"📊 本次成功通路：{', '.join(succeeded_carriers) or '無'}")
    print(f"📊 合計有效站點：{len(all_stations)} 筆")
    print("=" * 50)

    if not all_stations:
        print("❌ 本次未抓到任何站點資料，終止寫入以保護既有資料。")
        return 1

    save_stations_csv(all_stations, args.output)

    if args.csv_only:
        print("ℹ️ 已啟用 --csv-only，略過推送至 GAS。")
        return 0

    if not args.url or not args.api_key:
        print("ℹ️ 未提供 GAS_WEBAPP_URL 或 STOREFRONT_API_KEY，已完成本機 CSV 輸出（可至後台一鍵匯入）。")
        return 0

    res = push_to_gas(args.url, args.api_key, all_stations, succeeded_carriers)
    print(f"🎉 雲端同步完成：{res.get('message')}")
    print(f"📌 各通路最新站點數：{json.dumps(res.get('countsByCarrier', {}), ensure_ascii=False)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

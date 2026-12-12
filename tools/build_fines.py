#!/usr/bin/env python3
"""Extract KUpAP fines measured in the tax-free minimum.

The official unit is the неоподатковуваний мінімум доходів громадян.
Amounts are exact fractions: integers, halves, and tenths. A hryvnia
value is not computed. Float is not used. In ``від однієї до двох тисяч``
the noun is written once and applies to both ends, so the low end is 1000.
A low end that already names a hundred, as in ``від п'ятисот до однієї тисячі``,
stays 500.

Each amount is the number phrase that ends at the unit. ``від A до B``
is a range only when both phrases sit immediately around ``до``. A colon
list such as article 132-1 keeps the NMDG figure and leaves the percent
condition in the leftover words. ``не може перевищувати`` is a competence
ceiling. ``штраф до N`` has no lower bound. Four articles replace unpaid
work with a fine at a fixed rate; those stay rates, not fake ranges.
"""

from __future__ import annotations

import hashlib
import json
import math
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_CORPUS = ROOT.parent / "source-of-truth"
DEFAULT_SKELETON = ROOT.parent / "skeleton"

CORPUS_COMMIT = "736055ecb1cecf8a1a739a04ae59545ebcbd44fd"
SKELETON_COMMIT = "5e4ee771264b0e8c4acf450f485b7f266fd13a65"
SOURCE_SHA256 = "3293361485b42657a2fd5fc686e196c3d4987e95e2076b4b0251d962e25759b0"
NREG = "8073-10"
EDITION_DATE = "2026-11-15"
EXPECTED_ARTICLES = 784

HEADING_RE = re.compile(r"^###### Стаття\s+(\d+(?:\s*-\s*\d+)*)\.?\s*(.*)$")
PART_RE = re.compile(r"^(\d+)\\\.(?:\s|$)")
LINK_RE = re.compile(r"\[([^\]]*)\]\([^)]*\)")
UNIT_RE = re.compile(
    r"неоподатковуваних мінімумів доходів громадян"
    r"|неоподатковуваного мінімуму доходів громадян"
    r"|неоподатковуваному мінімуму доходів громадян"
    r"|неоподатковуваним мінімумам доходів громадян"
    r"|неоподатковуваних мінімуми доходів громадян"
    r"|неоподатковуваний мінімум доходів громадян"
)
OUTSIDE_RE = re.compile(
    r"штрафу в (п'ятикратному|десятикратному|двадцятикратному|тридцятикратному) "
    r"розмірі від вартості (проїзду|однієї години)"
)
RATE_RE = re.compile(
    r"(чотири|один) (години|годин|день|дня)"
    r"(?: \S+){0,12} дорівню(?:ють|є) (одному|п'ятьом)\s*$"
)

UNITS = {
    "одного": 1,
    "однієї": 1,
    "один": 1,
    "двох": 2,
    "трьох": 3,
    "чотирьох": 4,
    "п'яти": 5,
    "шести": 6,
    "семи": 7,
    "восьми": 8,
    "дев'яти": 9,
}
TEENS = {
    "одинадцяти": 11,
    "дванадцяти": 12,
    "тринадцяти": 13,
    "чотирнадцяти": 14,
    "п'ятнадцяти": 15,
    "шістнадцяти": 16,
    "сімнадцяти": 17,
    "вісімнадцяти": 18,
    "дев'ятнадцяти": 19,
}
TENS = {
    "десяти": 10,
    "двадцяти": 20,
    "тридцяти": 30,
    "сорока": 40,
    "п'ятдесяти": 50,
    "п'ятидесяти": 50,
    "п'ятдесят": 50,
    "шістдесяти": 60,
    "сімдесяти": 70,
    "вісімдесяти": 80,
    "дев'яноста": 90,
}
HUNDREDS = {
    "ста": 100,
    "двохсот": 200,
    "трьохсот": 300,
    "чотирьохсот": 400,
    "п'ятисот": 500,
    "п'ятсот": 500,
    "шестисот": 600,
    "шістсот": 600,
    "семисот": 700,
    "восьмисот": 800,
    "вісімсот": 800,
    "дев'ятисот": 900,
}
THOUSANDS = {"тисячі", "тисяч", "тисяча", "тисячу"}
MULTIPLIERS = {
    "п'ятикратному": 5,
    "десятикратному": 10,
    "двадцятикратному": 20,
    "тридцятикратному": 30,
}
MAX_WORDS = 8


class ParseError(ValueError):
    pass


def parse_key(raw: str) -> tuple[int, ...]:
    parts = tuple(int(piece) for piece in re.split(r"\s*-\s*", raw) if piece)
    if not parts or len(parts) > 3 or any(part <= 0 for part in parts):
        raise ParseError(f"article key: {raw}")
    return parts


def code_of(key: tuple[int, ...]) -> int:
    a = key[0]
    b = key[1] if len(key) > 1 else 0
    c = key[2] if len(key) > 2 else 0
    if b >= 100 or c >= 100:
        raise ParseError(f"article key does not fit the code: {key}")
    return a * 10000 + b * 100 + c


def article_label(key: tuple[int, ...]) -> str:
    return "-".join(str(part) for part in key)


def soften(line: str) -> str:
    text = (
        line.replace("\u2019", "'")
        .replace("\u2018", "'")
        .replace("\u02bc", "'")
        .replace("`", "'")
    )
    text = LINK_RE.sub(r"\1", text)
    text = re.sub(r"<[^>]+>", " ", text)
    text = text.replace("\\", "")
    text = text.replace("%", "pct")
    text = text.lower()
    text = re.sub(r"[^0-9a-zа-яіїєґ',\s]", " ", text)
    text = re.sub(r"(?<!\d),|,(?!\d)", " ", text)
    return re.sub(r"\s+", " ", text).strip()


def reduced(num: int, den: int) -> tuple[int, int]:
    if den <= 0 or num <= 0:
        return (0, 0)
    divisor = math.gcd(num, den)
    return (num // divisor, den // divisor)


def parse_small(tokens: list[str]) -> int | None:
    if not tokens:
        return 0
    total = 0
    if tokens[0] in HUNDREDS:
        total += HUNDREDS[tokens[0]]
        tokens = tokens[1:]
    if not tokens:
        return total
    if len(tokens) > 2:
        return None
    if len(tokens) == 1:
        word = tokens[0]
        if word in TEENS:
            return total + TEENS[word]
        if word in TENS:
            return total + TENS[word]
        if word in UNITS:
            return total + UNITS[word]
        return None
    if tokens[0] in TENS and tokens[1] in UNITS:
        return total + TENS[tokens[0]] + UNITS[tokens[1]]
    return None


def parse_integer(tokens: list[str]) -> int | None:
    positions = [index for index, token in enumerate(tokens) if token in THOUSANDS]
    if len(positions) > 1:
        return None
    if len(positions) == 1:
        index = positions[0]
        head, tail = tokens[:index], tokens[index + 1 :]
        if head:
            multiplier = parse_small(head)
            if multiplier is None or multiplier <= 0:
                return None
        else:
            multiplier = 1
        if tail:
            rest = parse_small(tail)
            if rest is None:
                return None
        else:
            rest = 0
        return multiplier * 1000 + rest
    if not tokens:
        return None
    return parse_small(tokens)


def parse_number(tokens: list[str]) -> tuple[int, int] | None:
    if not tokens:
        return None
    if len(tokens) == 1:
        decimal = re.fullmatch(r"(\d+),(\d+)", tokens[0])
        if decimal:
            whole, fraction = decimal.group(1), decimal.group(2)
            den = 10 ** len(fraction)
            num = int(whole) * den + int(fraction)
            frac = reduced(num, den)
            return frac if frac[0] > 0 else None
        if re.fullmatch(r"\d+", tokens[0]):
            value = int(tokens[0])
            return (value, 1) if value > 0 else None
    core = tokens
    half = False
    if len(tokens) >= 3 and tokens[-2] == "з" and tokens[-1] == "половиною":
        half = True
        core = tokens[:-2]
        if not core:
            return None
    if any(re.search(r"\d", token) for token in core):
        return None
    value = parse_integer(core)
    if value is None or value <= 0:
        return None
    if half:
        return reduced(value * 2 + 1, 2)
    return (value, 1)


def longest_number_suffix(
    tokens: list[str],
) -> tuple[int, tuple[int, int], str] | None:
    limit = min(MAX_WORDS, len(tokens))
    for length in range(limit, 0, -1):
        start = len(tokens) - length
        frac = parse_number(tokens[start:])
        if frac is not None:
            return start, frac, " ".join(tokens[start:])
    return None


def parse_rate(text: str) -> dict:
    match = RATE_RE.search(text)
    if match is None:
        raise ParseError(f"unparsed rate: {text}")
    count = {"чотири": 4, "один": 1}[match.group(1)]
    basis = "hour" if match.group(2).startswith("годин") else "day"
    amount = {"одному": (1, 1), "п'ятьом": (5, 1)}[match.group(3)]
    return {
        "kind": "rate",
        "basis": basis,
        "basisCount": count,
        "basisPhrase": f"{match.group(1)} {match.group(2)}",
        "amount": amount,
        "amountPhrase": match.group(3),
    }


def share_thousands(
    low: tuple[int, int],
    low_phrase: str,
    high: tuple[int, int],
    high_phrase: str,
) -> tuple[int, int]:
    """``від однієї до двох тисяч`` is 1000..2000. The noun is written once.

    A low end that already says ``ста`` or ``п'ятисот`` keeps its own amount:
    ``від п'ятисот до однієї тисячі`` is 500..1000. Sharing applies only when
    the scaled low end still does not exceed the high end.
    """
    low_tokens = low_phrase.split()
    high_tokens = high_phrase.split()
    if any(token in THOUSANDS for token in low_tokens):
        return low
    if not any(token in THOUSANDS for token in high_tokens):
        return low
    if any(token in HUNDREDS for token in low_tokens):
        return low
    if low[1] != 1 or high[1] != 1:
        raise ParseError(f"shared thousand on a fraction: {low_phrase} / {high_phrase}")
    scaled = (low[0] * 1000, 1)
    if not frac_le(scaled, high):
        return low
    return scaled


def parse_segment(segment: str) -> dict:
    text = segment.strip()
    if "дорівню" in text:
        return parse_rate(text)
    tokens = text.split() if text else []
    found = longest_number_suffix(tokens)
    if found is None:
        raise ParseError(f"no amount before the unit: {text}")
    start, high, high_phrase = found
    previous = tokens[start - 1] if start else ""
    if previous == "до":
        left = tokens[: start - 1]
        low_found = longest_number_suffix(left)
        if (
            low_found is not None
            and low_found[0] > 0
            and left[low_found[0] - 1] == "від"
        ):
            _low_start, low, low_phrase = low_found
            low = share_thousands(low, low_phrase, high, high_phrase)
            return {
                "kind": "range",
                "low": low,
                "high": high,
                "lowPhrase": low_phrase,
                "highPhrase": high_phrase,
            }
        return {"kind": "maximum", "high": high, "highPhrase": high_phrase}
    if "перевищувати" in tokens:
        return {"kind": "ceiling", "high": high, "highPhrase": high_phrase}
    if previous == "від":
        raise ParseError(f"від without до: {text}")
    return {"kind": "fixed", "high": high, "highPhrase": high_phrase}


def amounts_in(soft: str) -> list[dict]:
    matches = list(UNIT_RE.finditer(soft))
    found = []
    cursor = 0
    for match in matches:
        found.append(parse_segment(soft[cursor : match.start()]))
        cursor = match.end()
    return found


def frac_le(left: tuple[int, int], right: tuple[int, int]) -> bool:
    return left[0] * right[1] <= right[0] * left[1]


def frac_dict(frac: tuple[int, int]) -> dict[str, int]:
    num, den = frac
    if den <= 0 or num <= 0 or math.gcd(num, den) != 1:
        raise ParseError(f"fraction is not a positive reduced rational: {frac}")
    return {"num": num, "den": den}


def locate(record: dict, article: dict, index: int, line_no: int) -> dict:
    located = {
        "article": article["article"],
        "key": list(article["key"]),
        "code": article["code"],
        "headingOrdinal": article["headingOrdinal"],
        "part": article["part"],
        "index": index,
        "line": line_no,
        "kind": record["kind"],
        "excluded": article["excluded"],
    }
    if record["kind"] == "rate":
        located["basis"] = record["basis"]
        located["basisCount"] = record["basisCount"]
        located["basisPhrase"] = record["basisPhrase"]
        located["amount"] = frac_dict(record["amount"])
        located["amountPhrase"] = record["amountPhrase"]
        return located
    if record["kind"] == "range":
        if not frac_le(record["low"], record["high"]):
            raise ParseError(f"range is reversed: {record}")
        located["low"] = frac_dict(record["low"])
        located["lowPhrase"] = record["lowPhrase"]
    located["high"] = frac_dict(record["high"])
    located["highPhrase"] = record["highPhrase"]
    if record["kind"] == "fixed":
        located["low"] = frac_dict(record["high"])
        located["lowPhrase"] = record["highPhrase"]
    return located


def outside_fine(soft: str) -> dict | None:
    if "кратному" not in soft:
        return None
    match = OUTSIDE_RE.search(soft)
    if match is None:
        raise ParseError(f"unparsed multiple fine: {soft}")
    basis = "fare" if match.group(2) == "проїзду" else "parkingHour"
    return {
        "kind": "multiple",
        "multiplier": MULTIPLIERS[match.group(1)],
        "multiplierPhrase": match.group(1),
        "basis": basis,
    }


def walk(lines: list[str]) -> dict:
    fines = []
    outside = []
    thresholds = []
    article: dict | None = None
    seen: dict[tuple[int, ...], int] = defaultdict(int)
    headings = 0
    next_index = 0
    for line_no, line in enumerate(lines, 1):
        if line.lstrip().startswith(">"):
            continue
        heading = HEADING_RE.match(line)
        if heading:
            key = parse_key(heading.group(1))
            headings += 1
            seen[key] += 1
            article = {
                "article": article_label(key),
                "key": key,
                "code": code_of(key),
                "headingOrdinal": seen[key],
                "part": None,
                "excluded": "виключено" in heading.group(2).lower(),
            }
            next_index = 1
            continue
        part = PART_RE.match(line)
        if part and article is not None:
            article["part"] = int(part.group(1))
        soft = soften(line)
        if not soft:
            continue
        if "неоподатков" in soft and UNIT_RE.search(soft) is None:
            raise ParseError(f"line {line_no}: unknown unit spelling: {soft[:240]}")
        if article is None and ("штраф" in soft or "неоподатков" in soft):
            raise ParseError(f"line {line_no}: amount before the first article")
        try:
            multiple = outside_fine(soft) if "штраф" in soft else None
        except ParseError as exc:
            raise ParseError(f"line {line_no}: {exc}") from exc
        if multiple is not None:
            if UNIT_RE.search(soft):
                raise ParseError(f"line {line_no}: multiple fine also names the tax-free minimum")
            assert article is not None
            outside.append(
                {
                    "article": article["article"],
                    "key": list(article["key"]),
                    "code": article["code"],
                    "headingOrdinal": article["headingOrdinal"],
                    "part": article["part"],
                    "line": line_no,
                    "excluded": article["excluded"],
                    **multiple,
                }
            )
            continue
        if UNIT_RE.search(soft) is None:
            continue
        assert article is not None
        if "штраф" not in soft:
            thresholds.append(
                {
                    "article": article["article"],
                    "key": list(article["key"]),
                    "code": article["code"],
                    "headingOrdinal": article["headingOrdinal"],
                    "line": line_no,
                    "excluded": article["excluded"],
                }
            )
            continue
        try:
            units = amounts_in(soft)
        except ParseError as exc:
            raise ParseError(f"line {line_no} article {article['article']}: {exc}") from exc
        for record in units:
            fines.append(locate(record, article, next_index, line_no))
            next_index += 1
    if headings != EXPECTED_ARTICLES:
        raise ParseError(f"heading count {headings} != {EXPECTED_ARTICLES}")
    return {"fines": fines, "outside": outside, "thresholds": thresholds, "headings": headings}


def git_head(path: Path) -> str:
    result = subprocess.run(
        ["git", "-C", str(path), "rev-parse", "HEAD"],
        check=True,
        capture_output=True,
        text=True,
    )
    return result.stdout.strip()


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def skeleton_groups(skeleton: Path) -> dict[int, list[dict]]:
    data = json.loads((skeleton / "data" / "skeleton.json").read_text(encoding="utf-8"))
    act = next(item for item in data["acts"] if item["slug"] == NREG)
    if len(act["articles"]) != EXPECTED_ARTICLES:
        raise ParseError("skeleton article count changed")
    groups: dict[int, list[dict]] = defaultdict(list)
    for article in act["articles"]:
        groups[article["code"]].append(article)
    return groups


def check_against_skeleton(fines: list[dict], outside: list[dict], groups: dict[int, list[dict]]) -> None:
    for record in fines + outside:
        group = groups.get(record["code"])
        if not group:
            raise ParseError(f"line {record['line']}: code {record['code']} is not a KUpAP article")
        ordinal = record["headingOrdinal"]
        if ordinal < 1 or ordinal > len(group):
            raise ParseError(f"line {record['line']}: heading ordinal {ordinal} for {record['code']}")
        article = group[ordinal - 1]
        if article["key"] != record["key"] or article["excluded"] != record["excluded"]:
            raise ParseError(
                f"line {record['line']}: article {record['article']} does not match the skeleton"
            )


def by_line(fines: list[dict], line_no: int) -> list[dict]:
    return [fine for fine in fines if fine["line"] == line_no]


def expect_bound(fines: list[dict], line_no: int, expected: list[tuple]) -> None:
    found = by_line(fines, line_no)
    if len(found) != len(expected):
        raise ParseError(f"line {line_no}: {len(found)} amounts, expected {len(expected)}")
    for fine, (kind, low, high, code) in zip(found, expected):
        if fine["kind"] != kind or fine["code"] != code:
            raise ParseError(f"line {line_no}: {fine['kind']} {fine['code']}")
        if kind == "range" or kind == "fixed":
            got_low = (fine["low"]["num"], fine["low"]["den"])
            if got_low != low:
                raise ParseError(f"line {line_no}: low {got_low} != {low}")
        got_high = (fine["high"]["num"], fine["high"]["den"])
        if got_high != high:
            raise ParseError(f"line {line_no}: high {got_high} != {high}")


def check_corpus(parsed: dict) -> None:
    fines = parsed["fines"]
    expect_bound(fines, 1407, [("range", (30, 1), (100, 1), 410000)])
    expect_bound(
        fines,
        1617,
        [
            ("range", (1000, 1), (2000, 1), 440300),
            ("range", (2000, 1), (10000, 1), 440300),
        ],
    )
    expect_bound(
        fines,
        3465,
        [
            ("maximum", None, (5, 1), 1040100),
            ("range", (7, 1), (20, 1), 1040100),
        ],
    )
    expect_bound(fines, 3453, [("range", (1, 2), (1, 1), 1040000)])
    expect_bound(fines, 4902, [("range", (1, 10), (1, 2), 1340000)])
    expect_bound(fines, 8637, [("range", (5, 2), (5, 1), 1840100)])
    expect_bound(
        fines,
        4713,
        [("fixed", (30, 1), (30, 1), 1320100), ("fixed", (40, 1), (40, 1), 1320100)],
    )
    expect_bound(
        fines,
        4719,
        [
            ("fixed", (500, 1), (500, 1), 1320100),
            ("fixed", (1000, 1), (1000, 1), 1320100),
            ("fixed", (2000, 1), (2000, 1), 1320100),
            ("fixed", (3000, 1), (3000, 1), 1320100),
        ],
    )
    if any(fine["high"]["num"] in {5, 10} and fine["high"]["den"] != 1 for fine in by_line(fines, 4719)):
        raise ParseError("article 132-1 percent condition became a fine")
    expect_bound(fines, 4728, [("fixed", (3000, 1), (3000, 1), 1320100)])
    expect_bound(fines, 11448, [("ceiling", None, (40, 1), 2240000)])
    expect_bound(fines, 11511, [("ceiling", None, (100, 1), 2280000)])
    expect_bound(fines, 11547, [("maximum", None, (80, 1), 2300100)])
    rates = [fine for fine in fines if fine["kind"] == "rate"]
    expected_rates = [
        (14767, 3210100, "hour", 4, (1, 1)),
        (14809, 3210400, "hour", 4, (5, 1)),
        (14836, 3220000, "day", 1, (1, 1)),
        (14881, 3250000, "day", 1, (1, 1)),
    ]
    if len(rates) != len(expected_rates):
        raise ParseError(f"rate count {len(rates)}")
    for fine, (line_no, code, basis, count, amount) in zip(rates, expected_rates):
        got = (fine["amount"]["num"], fine["amount"]["den"])
        if (fine["line"], fine["code"], fine["basis"], fine["basisCount"], got) != (
            line_no,
            code,
            basis,
            count,
            amount,
        ):
            raise ParseError(f"rate mismatch: {fine}")
    if len(parsed["outside"]) != 7:
        raise ParseError(f"outside count {len(parsed['outside'])}")
    multipliers = sorted(item["multiplier"] for item in parsed["outside"])
    if multipliers != [5, 10, 10, 10, 20, 20, 30]:
        raise ParseError(f"outside multipliers {multipliers}")
    for fine in fines:
        if fine["kind"] in {"range", "fixed"} and not frac_le(
            (fine["low"]["num"], fine["low"]["den"]),
            (fine["high"]["num"], fine["high"]["den"]),
        ):
            raise ParseError(f"unordered range at line {fine['line']}")
        if fine["kind"] == "fixed" and fine["low"] != fine["high"]:
            raise ParseError(f"fixed ends differ at line {fine['line']}")
        if fine["part"] is not None and fine["part"] <= 0:
            raise ParseError(f"part must be absent or positive at line {fine['line']}")


def self_test() -> None:
    cases = {
        "0,5": (1, 2),
        "0,1": (1, 10),
        "двох з половиною": (5, 2),
        "однієї тисячі двохсот шістдесяти": (1260, 1),
        "тисячі п'ятсот": (1500, 1),
        "тисячі п'ятисот": (1500, 1),
        "п'ятидесяти": (50, 1),
        "п'ятдесяти": (50, 1),
        "п'ятдесят": (50, 1),
        "ста п'ятдесяти": (150, 1),
        "двохсот п'ятнадцяти": (215, 1),
        "шістсот тридцяти": (630, 1),
        "вісімдесяти восьми": (88, 1),
        "десяти тисяч": (10000, 1),
        "п'ятнадцяти тисяч": (15000, 1),
        "двох тисяч чотирьохсот": (2400, 1),
        "однієї тисячі п'ятисот": (1500, 1),
        "двадцяти одного": (21, 1),
        "сорока трьох": (43, 1),
    }
    for phrase, frac in cases.items():
        got = parse_number(phrase.split())
        if got != frac:
            raise ParseError(f"{phrase}: {got} != {frac}")
    samples = {
        "від 0,5 до одного": ("range", (1, 2), (1, 1)),
        "від двох з половиною до п'яти": ("range", (5, 2), (5, 1)),
        "від однієї до двох тисяч": ("range", (1000, 1), (2000, 1)),
        "від двох до десяти тисяч": ("range", (2000, 1), (10000, 1)),
        "від двох до трьох тисяч": ("range", (2000, 1), (3000, 1)),
        "від п'ятисот до однієї тисячі": ("range", (500, 1), (1000, 1)),
        "від ста до однієї тисячі": ("range", (100, 1), (1000, 1)),
        "у розмірі п'ятисот": ("fixed", None, (500, 1)),
        "до п'яти": ("maximum", None, (5, 1)),
        "не може перевищувати сорока": ("ceiling", None, (40, 1)),
        "включно однієї тисячі": ("fixed", None, (1000, 1)),
        "від 5pct до 10pct включно однієї тисячі": ("fixed", None, (1000, 1)),
    }
    for phrase, (kind, low, high) in samples.items():
        got = parse_segment(phrase)
        if got["kind"] != kind or got["high"] != high:
            raise ParseError(f"{phrase}: {got}")
        if kind in {"range", "fixed"} and got.get("low", got["high"]) != (low or high):
            raise ParseError(f"{phrase}: low {got}")
    rate = parse_segment(
        "чотири години невідбутих громадських робіт дорівнюють п'ятьом"
    )
    if rate["basis"] != "hour" or rate["basisCount"] != 4 or rate["amount"] != (5, 1):
        raise ParseError(f"rate: {rate}")
    if code_of((163,)) != 1630000 or code_of((132, 1)) != 1320100:
        raise ParseError("code_of")
    if code_of((96, 10, 1)) != 961001:
        raise ParseError("code_of suffix")


def counts_of(fines: list[dict]) -> dict[str, int]:
    counts = {kind: 0 for kind in ("range", "fixed", "maximum", "ceiling", "rate")}
    for fine in fines:
        counts[fine["kind"]] += 1
    return counts


def lean_frac(frac: dict) -> str:
    return f"{{ num := {frac['num']}, den := {frac['den']} }}"


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def lean_part(value: int | None) -> str:
    return "0" if value is None else str(value)


def emit_bound(fine: dict, with_low: bool) -> str:
    fields = [
        f"code := {fine['code']}",
        f"headingOrdinal := {fine['headingOrdinal']}",
        f"part := {lean_part(fine['part'])}",
        f"index := {fine['index']}",
        f"line := {fine['line']}",
    ]
    if with_low:
        fields.append(f"low := {lean_frac(fine['low'])}")
    fields.append(f"high := {lean_frac(fine['high'])}")
    fields.append(f"excluded := {lean_bool(fine['excluded'])}")
    return "  { " + ", ".join(fields) + " },"


def emit_rate(fine: dict) -> str:
    fields = [
        f"code := {fine['code']}",
        f"headingOrdinal := {fine['headingOrdinal']}",
        f"part := {lean_part(fine['part'])}",
        f"index := {fine['index']}",
        f"line := {fine['line']}",
        f"basis := RateBasis.{fine['basis']}",
        f"basisCount := {fine['basisCount']}",
        f"amount := {lean_frac(fine['amount'])}",
        f"excluded := {lean_bool(fine['excluded'])}",
    ]
    return "  { " + ", ".join(fields) + " },"


def emit_list(name: str, type_name: str, rows: list[str]) -> list[str]:
    if not rows:
        return [f"def {name} : List {type_name} := []", ""]
    return [f"def {name} : List {type_name} := [", *rows, "]", ""]


def emit_lean(data: dict) -> str:
    fines = data["fines"]
    ranges = [emit_bound(fine, True) for fine in fines if fine["kind"] == "range"]
    fixeds = [emit_bound(fine, True) for fine in fines if fine["kind"] == "fixed"]
    maxima = [emit_bound(fine, False) for fine in fines if fine["kind"] == "maximum"]
    ceilings = [emit_bound(fine, False) for fine in fines if fine["kind"] == "ceiling"]
    rates = [emit_rate(fine) for fine in fines if fine["kind"] == "rate"]
    counts = data["counts"]
    lines = [
        "import KupapFines.Basic",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 20000",
        "",
        "namespace KupapFines.Generated",
        "",
        "open KupapFines",
        "",
        f"/- Corpus commit `{data['corpusCommit']}`. -/",
        "",
    ]
    lines += emit_list("ranges", "Bound", ranges)
    lines += emit_list("fixeds", "Bound", fixeds)
    lines += emit_list("maxima", "Cap", maxima)
    lines += emit_list("ceilings", "Cap", ceilings)
    lines += emit_list("rates", "Rate", rates)
    lines += [
        "def boundsOrdered (xs : List Bound) : Bool :=",
        "  xs.all fun item =>",
        "    Frac.wf item.low && Frac.wf item.high && Frac.le item.low item.high",
        "",
        "def fixedOk (xs : List Bound) : Bool :=",
        "  xs.all fun item =>",
        "    Frac.wf item.low && Frac.wf item.high && Frac.eq item.low item.high",
        "",
        "def capsOk (xs : List Cap) : Bool :=",
        "  xs.all fun item => Frac.wf item.high",
        "",
        "def ratesOk (xs : List Rate) : Bool :=",
        "  xs.all fun item => decide (0 < item.basisCount) && Frac.wf item.amount",
        "",
        "theorem ranges_ordered : boundsOrdered ranges = true := by decide",
        "theorem fixed_equal : fixedOk fixeds = true := by decide",
        "theorem maxima_wf : capsOk maxima = true := by decide",
        "theorem ceilings_wf : capsOk ceilings = true := by decide",
        "theorem rates_wf : ratesOk rates = true := by decide",
        "",
        f"theorem range_count : ranges.length = {counts['range']} := rfl",
        f"theorem fixed_count : fixeds.length = {counts['fixed']} := rfl",
        f"theorem maximum_count : maxima.length = {counts['maximum']} := rfl",
        f"theorem ceiling_count : ceilings.length = {counts['ceiling']} := rfl",
        f"theorem rate_count : rates.length = {counts['rate']} := rfl",
        "",
        "end KupapFines.Generated",
        "",
    ]
    return "\n".join(lines)


def build(corpus: Path, skeleton: Path) -> dict:
    self_test()
    if git_head(corpus) != CORPUS_COMMIT:
        raise SystemExit("source-of-truth HEAD is not the pinned commit")
    if git_head(skeleton) != SKELETON_COMMIT:
        raise SystemExit("skeleton HEAD is not the pinned commit")
    act = corpus / "acts" / NREG
    source_hash = sha256(act / "source.htm")
    meta = json.loads((act / "meta.json").read_text(encoding="utf-8"))
    if source_hash != SOURCE_SHA256 or meta["sha256"] != SOURCE_SHA256:
        raise SystemExit("KUpAP source.htm hash does not match the pin")
    if meta["nreg"] != NREG or meta["edition_date"] != EDITION_DATE:
        raise SystemExit("KUpAP meta.json does not match the pin")
    text_path = act / "text.md"
    lines = text_path.read_text(encoding="utf-8").splitlines()
    parsed = walk(lines)
    check_corpus(parsed)
    check_against_skeleton(parsed["fines"], parsed["outside"], skeleton_groups(skeleton))
    counts = counts_of(parsed["fines"])
    return {
        "corpusCommit": CORPUS_COMMIT,
        "skeletonCommit": SKELETON_COMMIT,
        "nreg": NREG,
        "editionDate": EDITION_DATE,
        "sourceSha256": SOURCE_SHA256,
        "textSha256": sha256(text_path),
        "unit": "неоподатковуваний мінімум доходів громадян",
        "articleCount": parsed["headings"],
        "counts": {
            **counts,
            "outside": len(parsed["outside"]),
            "thresholds": len(parsed["thresholds"]),
        },
        "fines": parsed["fines"],
        "outside": parsed["outside"],
        "thresholds": parsed["thresholds"],
    }


def write_outputs(data: dict) -> None:
    data_path = ROOT / "data" / "fines.json"
    lean_path = ROOT / "KupapFines" / "Generated.lean"
    data_path.parent.mkdir(parents=True, exist_ok=True)
    lean_path.parent.mkdir(parents=True, exist_ok=True)
    data_path.write_text(
        json.dumps(data, ensure_ascii=False, indent=2) + "\n",
        encoding="utf-8",
    )
    lean_path.write_text(emit_lean(data), encoding="utf-8")


def main() -> None:
    corpus = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_CORPUS
    skeleton = Path(sys.argv[2]) if len(sys.argv) > 2 else DEFAULT_SKELETON
    data = build(corpus, skeleton)
    write_outputs(data)
    counts = data["counts"]
    print(
        "fines",
        sum(counts[kind] for kind in ("range", "fixed", "maximum", "ceiling", "rate")),
    )
    for kind in ("range", "fixed", "maximum", "ceiling", "rate", "outside", "thresholds"):
        print(f"{kind} {counts[kind]}")


if __name__ == "__main__":
    main()

"""Prepare mathematical tables and numbered citations for Pandoc and XeLaTeX."""
import re


def split_table_row(line: str) -> list[str]:
    """Split a pipe row without splitting math, code spans, or escaped pipes.

    Pandoc itself understands those constructs. Keeping them intact here is
    essential: the width preprocessor must see the same cells as Pandoc.
    """
    row = line.strip()
    cells: list[str] = []
    start = 0
    math_end: str | None = None
    code_ticks = 0
    i = 0
    while i < len(row):
        char = row[i]
        if code_ticks:
            if char == "`":
                j = i
                while j < len(row) and row[j] == "`":
                    j += 1
                if j - i == code_ticks:
                    code_ticks = 0
                i = j
            else:
                i += 1
            continue
        if math_end:
            if row.startswith(math_end, i):
                i += len(math_end)
                math_end = None
            elif char == "\\":
                i += 2
            else:
                i += 1
            continue
        if char == "\\":
            if row.startswith("\\(", i):
                math_end = "\\)"
            elif row.startswith("\\[", i):
                math_end = "\\]"
            i += 2
            continue
        if char == "`":
            j = i
            while j < len(row) and row[j] == "`":
                j += 1
            code_ticks = j - i
            i = j
            continue
        if char == "$":
            math_end = "$$" if row.startswith("$$", i) else "$"
            i += len(math_end)
            continue
        if char == "|":
            cells.append(row[start:i])
            start = i + 1
        i += 1
    if math_end:
        raise ValueError(f"Unclosed math delimiter in table row: {line.rstrip()}")
    if code_ticks:
        raise ValueError(f"Unclosed code span in table row: {line.rstrip()}")
    cells.append(row[start:])
    if row.startswith("|"):
        cells.pop(0)
    if cells and cells[-1] == "" and row.endswith("|"):
        cells.pop()
    return cells


def is_table_separator(line: str) -> bool:
    """Recognize a complete Markdown pipe-table separator row."""
    if "|" not in line:
        return False
    try:
        cells = split_table_row(line)
    except ValueError:
        return False
    return bool(cells) and all(re.fullmatch(r"\s*:?-{3,}:?\s*", c) for c in cells)


def _visible_cell_len(cell: str) -> int:
    """Estimate rendered column width of a Markdown/LaTeX table cell."""
    t = re.sub(r"\\(?:operatorname|mathrm|mathcal|mathbb|text)\{([^}]*)\}", r"\1", cell)
    t = re.sub(r"\\[a-zA-Z]+\{([^}]*)\}", r"\1", t)
    t = re.sub(r"\\[a-zA-Z]+", "X", t)
    t = re.sub(r"[`${}*_]", "", t)
    return max(len(t.strip()), 3)


def _max_word_len(cell: str) -> int:
    """Longest unbreakable plain-text token in a table cell."""
    t = re.sub(r"\$[^$]*\$", " ", cell)
    t = re.sub(r"[`*_{}()\[\],.:;!?/]", " ", t)
    words = [w for w in t.split() if len(w) > 1]
    return max((len(w) for w in words), default=4)


def preprocess_tables(lines: list[str]) -> list[str]:
    """Validate tables and scale column widths without imposing page blocks."""
    out: list[str] = []
    i = 0
    n = len(lines)
    fence: str | None = None
    while i < n:
        line = lines[i]
        stripped = line.rstrip("\n")
        marker = re.match(r"^\s*(`{3,}|~{3,})", line)
        if marker:
            token = marker.group(1)
            if fence is None:
                fence = token
            elif token[0] == fence[0] and len(token) >= len(fence):
                fence = None
            out.append(line)
            i += 1
            continue
        if fence:
            out.append(line)
            i += 1
            continue
        if "|" in stripped and i + 1 < n and is_table_separator(lines[i + 1]):
            k = i + 2
            while k < n and lines[k].strip() and "|" in lines[k]:
                k += 1
            table_rows = [l.rstrip("\n") for l in lines[i:k]]
            parsed_rows = [split_table_row(row) for row in table_rows]
            num_cols = len(parsed_rows[0])
            for offset, cells in enumerate(parsed_rows):
                if len(cells) != num_cols:
                    raise ValueError(
                        f"Table at line {i + 1}: row {i + offset + 1} has "
                        f"{len(cells)} cells; expected {num_cols}. Separate adjacent tables with a blank line."
                    )
                if offset > 1 and is_table_separator(table_rows[offset]):
                    raise ValueError(
                        f"Table at line {i + 1}: repeated separator at line {i + offset + 1}; "
                        "separate adjacent tables with a blank line."
                    )
            if num_cols > 0:
                col_widths = [0] * num_cols
                col_words = [4] * num_cols
                for offset, cells in enumerate(parsed_rows):
                    if offset == 1:
                        continue
                    for ci, cell in enumerate(cells):
                        col_widths[ci] = max(col_widths[ci], _visible_cell_len(cell))
                        col_words[ci] = max(col_words[ci], _max_word_len(cell))
                # Soften extreme length disparities with power damping, ensuring each
                # column accommodates its longest unbreakable word cleanly
                weights = [w ** 0.72 for w in col_widths]
                total_w = sum(weights) or 1.0
                target_dashes = 96
                sep_parts = [
                    "-" * max(10, int(round(1.15 * mw)), int(round(target_dashes * w / total_w)))
                    for w, mw in zip(weights, col_words)
                ]
                # Preserve explicit column alignment while changing widths.
                for ci, old in enumerate(parsed_rows[1]):
                    if old.strip().startswith(":"):
                        sep_parts[ci] = ":" + sep_parts[ci]
                    if old.strip().endswith(":"):
                        sep_parts[ci] += ":"
                table_rows[1] = "| " + " | ".join(sep_parts) + " |"
            for row in table_rows:
                out.append(row + "\n")
            i = k
            continue
        out.append(line)
        i += 1
    return out


def link_references(tex: str, *, wrap_locators: bool = False) -> str:
    """Link Pandoc's prose citations to the numbered list, leaving TeX math intact."""
    body, heading, refs = tex.partition(r"\section{References}")
    intro, start, rest = refs.partition(r"\begin{enumerate}")
    entries, end, tail = rest.partition(r"\end{enumerate}")
    if not heading or not start or not end:
        return tex

    # Pandoc escapes prose brackets as {[} ... {]}. Brackets in formulas
    # remain literal. Require a positive number and allow a source locator.
    pattern = re.compile(
        r"\{\[\}([1-9]\d*(?:,\s+[1-9]\d*)*)"
        r"(,\s+(?:§|Theorem|Lemmas?|Corollary|Definition|Example|Eq\.|p\.)[^\{\}]*?)?\{\]\}"
    )
    count = 0

    def anchor(match: re.Match[str]) -> str:
        nonlocal count
        count += 1
        return match[0] + rf" \leavevmode\raisebox{{1.2em}}[0pt][0pt]{{\hypertarget{{bib-{count}}}{{}}}}"

    entries = re.sub(r"^\\item\b", anchor, entries, flags=re.MULTILINE)
    if not count:
        return tex

    def cite(match: re.Match[str]) -> str:
        numbers = re.split(r",\s+", match[1])
        locator = " ".join((match[2] or "").split())
        if any(int(n) > count for n in numbers):
            raise ValueError(f"Citation outside bibliography: {match[0]}")
        if wrap_locators and len(numbers) == 1 and len(locator) > 14:
            # Long locators must be able to wrap across a text line.
            return rf"[\hyperlink{{bib-{numbers[0]}}}{{{numbers[0]}}}{locator}]"
        if len(numbers) == 1:
            return rf"\hyperlink{{bib-{numbers[0]}}}{{\mbox{{[{numbers[0]}{locator}]}}}}"
        links = ", ".join(rf"\hyperlink{{bib-{n}}}{{{n}}}" for n in numbers)
        return rf"\mbox{{[{links}{locator}]}}"

    # Keep inline references with the preceding word, even across Pandoc's
    # source line wraps. The bibliography anchors sit just above each item.
    def series(m):
        a, b = int(m[1]), int(m[2])
        if not 0 < a < b <= count:
            raise ValueError(f"Invalid citation range {m[0]}")
        return r"\mbox{[" + ", ".join(
            rf"\hyperlink{{bib-{k}}}{{{k}}}" for k in range(a, b+1)) + "]}"

    linked = pattern.sub(cite, body)
    linked = re.sub(r"\{\[\}([1-9]\d*)--([1-9]\d*)\{\]\}", series, linked)
    linked = re.sub(
        r"(?<=\S)(?:[ \t]+|\n[ \t]*)(?=\\(?:mbox\{\[)?hyperlink\{bib-)",
        "~", linked,
    )
    entries = entries.replace(r"\tightlist", "", 1)
    style = (
        "\n" + r"\renewcommand{\labelenumi}{[\arabic{enumi}]}" + "\n"
        + r"\setlength{\itemsep}{0.62em}\setlength{\parskip}{0pt}" + "\n"
        + r"\raggedright\interlinepenalty=10000" + "\n"
    )
    return (linked + heading + intro + r"\begingroup\small" + "\n"
            + start + style + entries + end + "\n" + r"\endgroup" + tail)

"""Exact finite checks for the graphs, matrices and words of Volume I."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TEXT = (ROOT / "what-present-relations-determine.md").read_text()
TRIPLES = tuple(product(range(3), repeat=3))
STATES = tuple(product(range(3), repeat=5))
START = (0, 1, 0, 0, 0)
LEAST = Counter("01 10 12 12 21 23 24 34 41 42".split())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def increment(x):
    return (x[0] - x[1]) % 3


def triple(rule, x):
    u, v, w = x[:3]
    values = {"v": v, "w": w, "z": (-v-w) % 3}
    return (-u-values[rule[0]]) % 3, u, values[rule[1]]


def directed_splits():
    """Test both directed rectangles on all ten pairs and retain timed blanks."""
    prefix = "euvweuweue"
    records = []
    for tail, expected in (("wed", ["de"]), ("wdw", ["wd"]), ("dwd", [])):
        word = prefix + tail + "e"
        links = list(zip(word, word[1:]))
        records.append([edge if set(edge) & set("uv") else None for edge in links])

        def passes(pair):
            for outward in (True, False):
                crossing = {(i, j) for i, j in links
                            if (i in pair) == outward and (j in pair) != outward}
                sources = {i for i, _ in crossing}
                targets = {j for _, j in crossing}
                if crossing != set(product(sources, targets)):
                    return False
            return True

        passing = ["".join(p) for p in combinations("uvwde", 2) if passes(p)]
        require(passing == expected, f"2.8 divisions for {tail}")
    require(records[0] == records[1] == records[2], "2.8 incident records")
    print("§2 · three walks, ten divisions each, identical timed reports at u and v")


def switching_example():
    """Apply the two printed matrices and compare the unbounded witness sets."""
    matrices = re.findall(r'([BC])=\\begin\{pmatrix\}(.+?)\\end\{pmatrix\}', TEXT)
    require([label for label, _ in matrices] == ["B", "C"], "§5 matrix labels")
    maps = {}
    for label, body in matrices:
        rows = [tuple(map(int, row.split("&"))) for row in body.split(r"\\")]
        require(len(rows) == 3 and all(len(row) == 3 for row in rows), "§5 matrix shape")
        maps[label] = {x: tuple(sum(a*b for a, b in zip(row, x)) % 3 for row in rows)
                       for x in TRIPLES}
    B, C = maps["B"], maps["C"]
    bad = {(a, b, c): (b, -c % 3, (-a-c) % 3) for a, b, c in TRIPLES}
    for route in (B, C, bad):
        require(set(route.values()) == set(TRIPLES), "§5 permutation")
        require(all((sum(y)-sum(x)) % 3 == x[0] for x, y in route.items()), "§5 calibration")

    # Each path stops at its first live predecessor. A visited silent point
    # needs to be expanded only once, however many paths reach it.
    def signs(x, routes):
        todo, seen, found = [x], set(), set()
        while todo:
            z = todo.pop()
            if z in seen:
                continue
            seen.add(z)
            for step in routes:
                y = step[z]
                if y[0]:
                    found.add(y[0])
                else:
                    todo.append(y)
        return found

    for x in TRIPLES:
        a, b, c = x
        require(B[x] == (b, c, -a % 3) and C[x] == (b, (c+b) % 3, (-a-b) % 3),
                "§5 comparison columns")
        expected = b or c or (-a % 3)
        require(signs(x, (B, C)) == ({expected} if expected else set()), "§5 switching")
    require(signs((1, 0, 1), (B, bad)) == {1, 2}, "§5 failure after one silence")

    # With opposite answers at x and y, no linear reader may kill x-y.
    for r, rank in ((1, 0), (2, 1), (3, 3)):
        step = {x: x[1:r] + (-x[0] % 3,) + x[r:] for x in TRIPLES}
        require(all((sum(y[:r])-sum(x[:r])) % 3 == x[0] for x, y in step.items()),
                "§5 rank table calibration")
        live = {x: -x[0] % 3 in signs(x, (step,)) for x in TRIPLES if x[0]}
        forbidden = {tuple((a-b) % 3 for a, b in zip(x, y))
                     for x, y in product(live, repeat=2) if live[x] != live[y]}
        kernel = {x for x in TRIPLES if rank == 0 or
                  (rank == 1 and x[1] == x[0]) or not any(x)}
        require(set(TRIPLES) - forbidden == kernel and len(kernel) == 3**(3-rank),
                f"§5 minimum rank at stop {r}")
        if r < 3:
            require(all(bit == (r == 1 or x[1] != x[0]) for x, bit in live.items()),
                    "§5 decoding")
    print("§5 · 27 states, arbitrary switching, a failed comparison and ranks 0, 1, 3")


def contact_trace(word):
    """Check every displayed source, old target and new target by substitution."""
    pattern = (r"^\| (\d+) \| \$\\mathsf ([eabcd])\\to\\mathsf ([eabcd])\$ \| "
               r"\$([^$]+)\$ \| \$([^$]+)\$ \| \$([^$]+)\$ \|$")
    rows = re.findall(pattern, TEXT, re.M)
    require(len(rows) == len(word) == 10, "7.1 trace length")
    roles = "eabcd"
    for n, (row, edge) in enumerate(zip(rows, edges(word)), 1):
        pos, source, target, *_ = row
        require(int(pos) == n and source+target == "".join(roles[int(d)] for d in edge),
                f"7.1 contact {n}")

    for x in STATES:
        initial = dict(zip("uvwyt", x))

        def value(expr):
            require(re.fullmatch(r"[+-]?[uvwyt](?:[+-][uvwyt])*", expr), expr)
            return sum((-1 if sign == "-" else 1)*initial[var]
                       for sign, var in re.findall(r"([+-]?)([uvwyt])", expr)) % 3

        held = dict(zip(roles, x))
        for pos, i, j, src, old, new in rows:
            require((held[i], held[j]) == (value(src), value(old)), f"7.1 inputs at {pos}")
            held[j] = (-held[i]-held[j]) % 3
            require(held[j] == value(new), f"7.1 output at {pos}")
        u, v, w, y, t = x
        require(tuple(held.values()) == ((-u-w) % 3, u, v, (v+w-y) % 3, (w-y+t) % 3),
                "7.1 complete map")
    print("§7 · all ten printed contacts on each of 243 assignments")



def examples_at_three_roles():
    def nonlinear(x):
        u, v, w = x
        r = w if v else 1-w
        return (-u-r) % 3, u, v

    def certificate(x):
        u, v, w = x
        if v != w:
            return (v-w) % 3
        return increment(x) if u != v else (2 if u == 0 else 0)

    require(set(map(nonlinear, TRIPLES)) == set(TRIPLES), "6.2 inverse")
    for x in TRIPLES:
        p = increment(x)
        require(certificate(nonlinear(x)) == (p or certificate(x)), "6.2 consistency")
        if p:
            require((x[0] == x[2]) == ((p+certificate(x)) % 3 == 0), "6.2 comparison")

    def frame(x):
        u, v, w = x
        return u, v, (w+v-u) % 3

    def event(rule, x):
        y = triple(rule, x)
        z = y if increment(y) else triple(rule, y)
        require(increment(z), "6.5 two silences")
        return z

    for x in TRIPLES:
        if increment(x):
            require(frame(event("wv", x)) == event("zw", frame(x)), "6.5 conjugacy")
            require(event("wz", x) == event("zv", x), "6.5 common change")
    x = (0, 1, 0)
    require((triple("wv", x), triple("zw", frame(x))) == ((0, 0, 1), (2, 0, 1)), "6.5 attempt")
    require((event("wv", x), event("zw", frame(x))) == ((2, 0, 0), (2, 0, 1)), "6.5 change")
    print("§6 · 27 triples, nonadditive certificate and comparisons at actual changes")


def edges(word):
    require(word.startswith("01") and word.endswith("1") and word.count("0") == 1, word)
    cycle = tuple(i+j for i, j in zip(word, word[1:]+word[0]))
    return cycle[1:] + cycle[:1]  # Begin immediately after the reply.


def transitions(word):
    contacts = [tuple(map(int, edge)) for edge in edges(word)]
    result = {}
    for x in STATES:
        y = list(x)
        for i, j in contacts:
            y[j] = (-y[i]-y[j]) % 3
        result[x] = tuple(y)
    require(len(set(result.values())) == len(STATES), f"Not a permutation: {word}")
    return result


def codes(module, definition):
    source = (ROOT / "lean" / "CfD" / (module + ".lean")).read_text()
    body = source.split(f"def {definition} :", 1)[1].split("\n\n", 1)[0]
    return re.findall(r'\| (\w+) => "([0-4]+)"', body)


def tours(path, counts):
    """Try every remaining outgoing edge. Only complete closed walks contribute."""
    if not counts and path.endswith("0"):
        yield path[:-1]
    for edge in counts:
        if edge[0] == path[-1]:
            yield from tours(path + edge[1], counts - Counter([edge]))


def short_orders():
    words = {int(k): word for k, word in re.findall(r"\| ([1-8]) \| `([0-4]+)`", TEXT)}
    require(sorted(words) == list(range(1, 9)), "7.1 table")
    require(codes("Presentation", "shortCode") == [(str(i-1), words[i]) for i in sorted(words)],
            "7.1 printed and formal words")
    require(len(set(words.values())) == 8 and set(tours("0", LEAST)) == set(words.values()),
            "7.3 least circulation")
    contact_trace(words[4])
    examples = re.findall(r"\| \$\\mathtt\{([vwz]{2})\}\$ \| `([0-4]+)` \|(?: `([0-4]+)`| —) \|",
                          TEXT.replace("**—**", "—"))
    printed = [(r, w) for r, w, _ in examples] + [(r, w) for r, _, w in examples if w]
    require([r for r, _ in printed] == "vw vz wv wz zv zw wv zw".split(), "7.3 laws")
    require(codes("Circulation", "code") == [(str(i), w) for i, (_, w) in enumerate(printed)],
            "7.3 printed and formal words")
    for i, (rule, word) in enumerate(printed):
        counts = Counter(edges(word))
        require(counts.keys() == LEAST.keys(), "7.3 support")
        if i >= 6:
            require(counts == LEAST + Counter(["12", "12", "21", "21"]), "7.3 matched counts")
        for x, y in transitions(word).items():
            require(y[:3] == triple(rule, x), f"7.3 law {rule}")
    print("§7 · exactly eight least-count orders and all eight circulation examples")
    return {i: transitions(w) for i, w in words.items()}


def selection(maps):
    # Pull the receiver row back through every allowed word. Its coefficients
    # on b, c, d tell us exactly which coordinates can matter at a live pair.
    basis = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    pull = {}
    for i, step in maps.items():
        columns = [step[x] for x in basis]
        pull[i] = {r: tuple(sum(a*b for a, b in zip(r, col)) % 3 for col in columns)
                   for r in STATES}
    winners = []
    for mask in range(1 << len(maps)):
        menu = tuple(i for i in sorted(maps) if mask & (1 << (i-1)))
        seen, todo = {basis[0]}, [basis[0]]
        while todo:
            row = todo.pop()
            for i in menu:
                new = pull[i][row]
                if new not in seen:
                    seen.add(new)
                    todo.append(new)
        used = {j for r in seen for j in range(2, 5) if r[j]}
        for j in range(2, 5):
            if used and used <= {j}:
                winners.append((menu, j))
    require(winners == [((4,), 2)], "7.2 selection")
    print("§7 · 768 menu and role choices, order 4 with b alone passes both tests")


def renewal(step):
    def reading(x):
        _, v, _, y, t = x
        return (y-t) % 3, (v-t) % 3

    def renews(x):
        a, b = reading(x)
        return reading(step[x]) == (b, (a+b) % 3)

    counts = Counter()
    for x, next_state in step.items():
        u, v, w, y, t = x
        inside = y == w and t == (v+w-u) % 3
        require((renews(x) and renews(next_state)) == inside, "7.4 two laps")
        if inside:
            a, b = reading(x)
            require(next_state[4] == t and reading(next_state)[0] == b, "7.4 reset")
            require(a == increment(x) and b == (u-w) % 3, "7.4 readout")
            counts["total"] += 1
            counts["constant"] += len(set(x)) == 1
            counts["silent_nonconstant"] += u == v != w
            counts["live"] += bool(a)
            counts["return"] += bool(a) and not b
            require((bool(a) and not b) == (u == w != v), "7.4 live return")
    require(counts == {"total": 27, "constant": 3, "silent_nonconstant": 6,
                       "live": 18, "return": 6}, "7.4 counts")
    print("§7 · 27 assignments, 3 constant, 6 silent and non-constant, 18 live (6 of them returns)")


def witnesses(routes):
    # Start with an actual change. Push its sign forward once, then keep
    # propagating it only through silent states. Every pair enters at most once.
    possible = {x: set() for x in STATES}
    pending = [(x, increment(x)) for x in STATES if increment(x)]
    while pending:
        x, sign = pending.pop()
        for route in routes:
            y = route[x]
            if sign not in possible[y]:
                possible[y].add(sign)
                if not increment(y):
                    pending.append((y, sign))
    return possible


def rank_check(pair, possible):
    def rows(x):
        u, v, w, y, t = x
        if pair == "AB":
            return ((u-w) % 3,)
        return increment(x), (v-t) % 3, (-u-v+w+t) % 3, (-u+v-y+t) % 3

    require(all(len(possible[x]) == 1 for x in STATES if increment(x)), "8.3 recall")
    answers = {x: -increment(x) % 3 in possible[x] for x in STATES if increment(x)}
    # A successful linear map can kill no difference between opposite answers.
    # Compare every remaining difference with the kernel of the proposed rows.
    forbidden = {tuple((a-b) % 3 for a, b in zip(x, y))
                 for x in answers if answers[x] for y in answers if not answers[y]}
    kernel = {z for z in STATES if not any(rows(z))}
    rank = 1 if pair == "AB" else 4
    require(set(STATES) - forbidden == kernel and len(kernel) == 3**(5-rank), f"8.3 {pair}")
    print(f"§8 · {pair} has minimum linear rank {rank} on all {len(answers)} live inputs")


def long_orders():
    data = re.findall(r"^\| ([ABCDFG]) \| `([0-4]+)` \| \$\(([0-2,]+)\)\$ \|$", TEXT, re.M)
    require("".join(k for k, _, _ in data) == "ABCDFG", "8.1 route table")
    require(codes("Presentation", "longCode") == [(k, word) for k, word, _ in data],
            "8.1 printed and formal words")
    moves = {}
    for k, word, output in data:
        require(Counter(edges(word)) == LEAST + Counter(["12", "21", "24", "42"]), "8.1 counts")
        moves[k] = transitions(word)
        require(moves[k][START] == tuple(map(int, output.split(","))), f"8.1 output {k}")
        require(all(y[1] == x[0] for x, y in moves[k].items()), f"8.1 calibration {k}")
    for x in STATES:
        require(moves["A"][x][:3] == moves["B"][x][:3] == triple("wv", x), "8.2 AB")
        require(moves["A"][x][0] == moves["C"][x][0], "8.2 AC")
    inverse = {k: {end: start for start, end in step.items()} for k, step in moves.items()}

    def earlier_forms(word):
        x = START
        forms = [x[0]]
        for k in word:
            x = inverse[k][x]
            forms.append(x[0])
        forms.append(x[1])  # The partner holds the receiver's preceding form.
        return forms[::-1]

    require(earlier_forms("A") == [0, 1, 0] and earlier_forms("CC") == [2, 1, 1, 0],
            "8.2 histories in Figure 1.1")

    def certificate(pair, x):
        u, v, w, y, t = x
        if pair == "AB":
            return (v-w if v != w else u-v) % 3
        rows = (v-t, -u-v+w+t, -u+v-y+t, -u+v+w+y+t)
        return next((n % 3 for n in rows if n % 3), 0)

    cases = {"AB": ({1}, (0, 0)), "FG": ({1}, (2, 1)),
             "AC": ({1, 2}, (0, 0)), "GD": ({1, 2}, (1, 2))}
    for pair, expected in cases.items():
        routes = [moves[k] for k in pair]
        possible = witnesses(routes)
        require((possible[START], tuple(f[START][0] for f in routes)) == expected, f"8.2 {pair}")
        if pair in ("AB", "FG"):
            for k in pair:
                for x, previous in inverse[k].items():
                    prior = increment(previous) or certificate(pair, previous)
                    require(certificate(pair, x) == prior, f"8.2 certificate {k} at {x}")
            rank_check(pair, possible)

    def trace(word):
        x = START
        forms = [x[0]]
        for k in word:
            x = moves[k][x]
            forms.append(x[0])
        return forms

    require(all(trace(w) == [0, 0, 2] for w in product("AC", repeat=2)), "8.2 first attempts")
    require(trace("AAA") == [0, 0, 2, 1] and trace("CCA") == [0, 0, 2, 2], "Figure 8.2")
    print("§8 · all four pairs at the common present, first A/C disagreement at attempt three")


if __name__ == "__main__":
    directed_splits()
    switching_example()
    examples_at_three_roles()
    orders = short_orders()
    selection(orders)
    renewal(orders[4])
    long_orders()

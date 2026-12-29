"""Check the paper index, declarations when present, and small exact examples."""
from fractions import Fraction
from itertools import combinations, product
from math import comb
from pathlib import Path
import os
import re

ROOT = Path(__file__).resolve().parent
PAPER = ROOT / "paper"
if not __debug__:
    raise SystemExit("Run without Python's -O option.")


def paper_checks():
    master = (PAPER / "sharp.tex").read_text(encoding="utf-8")
    files = re.findall(r"\\input\{([^}]+)\}", master)
    assert len(files) == len(set(files))
    assert {p.stem for p in PAPER.glob("*.tex")} == {"sharp", *files}
    bodies = [(PAPER / (s + ".tex")).read_text(encoding="utf-8") for s in files]
    tex = master + "\n" + "\n".join(bodies)
    assert not re.search(r"(^#|\*\*|\\sgn[A-Za-z]|\\Var[A-Za-z])", tex, re.M)
    for part in [master, *bodies]:
        stack = []
        for tag, env in re.findall(r"\\(begin|end)\{([^}]+)\}", part):
            if tag == "begin":
                stack.append(env)
            else:
                assert stack.pop() == env, (part[:65], env)
        assert not stack and part.count(r"\[") == part.count(r"\]")
        assert part.count("$") % 2 == 0

    lemmas = []
    for body in bodies:
        sections = re.findall(r"\\label\{sec:(\d+)\}", body)
        labels = re.findall(r"\\label\{lem:(\d+\.\d+)\}", body)
        if labels:
            assert sections == [str(1 + len(lemmas))]
            # Section 7 keeps its original endpoint number. The auxiliary
            # arguments are now inside that proof. Section 8 closes the theorem.
            start = 3 if sections == ["7"] else 1
            if start == 3:
                assert r"\setcounter{lemma}{2}" in body
            assert labels == [f"{sections[0]}.{j+start}" for j in range(len(labels))]
            assert body.count(r"\begin{lemma}") == len(labels)
            assert body.count(r"\begin{proof}") == len(labels) + (sections == ["8"])
            if sections == ["8"]:
                assert r"\begin{proof}[Proof of the theorem]" in body
            lemmas.append(labels)
    assert [len(s) for s in lemmas] == [6, 3, 7, 6, 4, 2, 1, 3]
    ids = [n for section in lemmas for n in section]
    for ref in re.findall(r"Lemmas?[~ ](\d+\.\d+)", tex):
        assert ref in ids, ref
    tags = set(re.findall(r"\\tag\{([0-9.]+)\}", tex))
    for ref in re.findall(r"(?:proves|gives|Apply|use|from|by|and|By) \(([0-9.]+)\)", tex):
        assert ref in tags, f"Missing equation ({ref})"
    cites = {k for keys in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
             for k in keys.split(",")}
    bib = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    assert sorted(cites) == sorted(bib), (cites, bib)
    assert tex.count(r"\begin{theorem}") == 1
    pdf = (PAPER / "sharp.pdf").read_bytes()
    assert pdf.startswith(b"%PDF-") and pdf.rstrip().endswith(b"%%EOF")
    index = (ROOT / "claims.md").read_text(encoding="utf-8")
    rows = [[cell.strip() for cell in l[1:-1].split("|")] for l in index.splitlines()
            if l.count("|") == 5 and l.startswith("| ") and not l.startswith("| Paper |")]
    assert list(dict.fromkeys(r[0] for r in rows if r[0][0].isdigit())) == ids
    assert {"Theorem", "Input A"} <= {r[0] for r in rows}
    print(f"Index and sources: {len(ids)} lemmas, {len(bib)} references, {len(rows)} rows.")
    return rows


def declaration_checks(rows):
    """Locate the named declarations in source. This does not elaborate them."""
    directory = Path(os.environ.get("SHARP_LEAN", ROOT / "lean")) / "Sharp"
    if "SHARP_LEAN" not in os.environ and not directory.exists():
        print("Lean sources absent. Set SHARP_LEAN for the additional name check.")
        return
    assert directory.is_dir(), directory
    project = directory.parent
    for document in ("claims.md", "README.md"):
        text = (ROOT / document).read_text(encoding="utf-8")
        for path in re.findall(r"\]\(lean/([^)]*)\)", text):
            # A separate source checkout can precede packaging of the project license.
            if path == "LICENSE" and "SHARP_LEAN" in os.environ:
                continue
            assert (project / path).exists(), (document, path)
    imports = {}
    todo = ["Sharp"]
    while todo:
        module = todo.pop()
        if module in imports:
            continue
        path = project / (module.replace(".", "/") + ".lean")
        imports[module] = text = path.read_text(encoding="utf-8")
        todo.extend(re.findall(r"^(?:public +)?import +(Sharp\.[\w.]+)", text, re.M))
    indexed = 0
    for number, _, sources, names in rows:
        if not names:
            continue
        paths = re.findall(r"\]\(lean/(Sharp/[^)]+)\.lean\)", sources)
        assert paths, (number, sources)
        modules = [p.replace("/", ".") for p in paths]
        for module in modules:
            assert module in imports, (number, module, "unreachable from Sharp.lean")
        texts = [imports[m] for m in modules]
        for name in re.findall(chr(96) + r"([^" + chr(96) + r"]+)" + chr(96), names):
            if name == "GradingGap.polynomial_five":
                continue
            # The development uses both nested namespaces and qualified theorem names.
            alternatives = []
            for t in texts:
                for prefix in re.findall(r"^namespace\s+(\S+)", t, re.M):
                    prefix = prefix.removeprefix("Sharp").lstrip(".")
                    if prefix and not name.startswith(prefix + "."):
                        continue
                    stem = name[len(prefix)+1:] if prefix else name
                    alternatives.append(re.search(
                        r"^(?:@\[[^]\n]+\]\s*)?(?:(?:noncomputable|protected)\s+)*"
                        r"(?:lemma|theorem|def|abbrev|structure)\s+" + re.escape(stem) +
                        r"(?=\s|\{|:|\()", t, re.M))
            assert any(alternatives), (number, name, sources)
            indexed += 1
    print(f"Found {indexed} internal declaration references in the import tree of Sharp.lean.")


def edge_checks():
    # A two-bit table specifies a multilinear function with arbitrary ties.
    sign = lambda x: 1 if x >= 0 else -1
    total = 0
    for q in product(range(-2, 3), repeat=4):
        f = list(map(sign, q))
        for i, k in ((1, 2), (2, 1)):
            field = [sign(q[x | k] - q[x & ~k]) for x in range(4)]
            for x in (0, k):
                y = x | i
                cut = f[x] != f[y]
                field_cut = field[x] != field[y]
                bad = cut and not field_cut and sign(q[y] - q[x]) != field[x]
                twice = f[y]*field[y] - f[x]*field[x]
                assert 2*cut <= twice + 2*field_cut + 4*bad
                assert not bad or f[1] != f[2]
                total += 1
    print(f"Derivative signs and exchanges: {total} edges with ties allowed.")


def symmetric_checks():
    for n in range(1, 11):
        for d in range(n + 1):
            boundaries = range((n-d)//2, (n-d)//2 + d)
            # Double the linear factors to keep their product integral.
            values = []
            for k in range(n+1):
                p = 1
                for j in boundaries:
                    p *= 2*(k-j)-1
                values.append(p >= 0)
            cuts = sum(values[k] != values[k+1] for k in range(n))
            assert cuts == d
            cost = sum((values[x.bit_count()] != values[(x ^ (1 << i)).bit_count()])
                       for x in range(1 << n) for i in range(n))
            assert cost == 2*n*sum(comb(n-1, j) for j in boundaries)

    for n in (129, 255, 257):
        for mu in (-17, 0, 4, 25):
            def linear(m, bias):
                return Fraction(m*sum(comb(m-1, j) for j in range(m)
                                      if -1 <= 2*j-(m-1)+bias < 1), 2**(m-1))
            total = squares = variances = errors = 0
            for j in range(128):
                size = n//128 + (j < n%128)
                outside = n-size
                for w in range(outside+1):
                    prob = Fraction(comb(outside, w), 2**outside)
                    delta = 2*w-outside
                    nu = mu+delta
                    expense = prob*linear(size, nu)
                    total += expense
                    squares += expense*(nu**2+delta**2)
                    variances += prob*size
                    errors += prob*delta**2
            assert total == linear(n, mu) and mu**2*total <= 2*squares
            assert variances == n and errors == 127*n
    print("Symmetric layers and balanced restrictions passed.")


def mesh_checks():
    # Opposite cells of two copies of the same law, no marginal independence.
    for n in range(1, 28):
        for i, j, k in combinations(range(n+3), 3):
            a, b, c, d = i, j-i-1, k-j-1, n+2-k
            p = min(a+b, c+d, a+c, b+d)
            assert 4*(a*d+b*c) >= p**2
    for m in range(4):
        k = 2*m+1
        B = 2*k
        for L in range(k, k+15):
            assert sorted(a for j in range(L) for a in (j, j+L)) == list(range(2*L))
            assert all(n <= 2*m*(n > 0)+L*(n >= k) for n in range(L+1))
        for u in product((-1, 1), repeat=B+1):
            excess = sum(x != y for x, y in zip(u, u[1:])) - (u[0] != u[-1])
            assert excess >= 0 and excess % 2 == 0
            if -u[k] in u[:k] and -u[k] in u[k+1:]:
                assert excess >= 2
    print("Half-arc pairs, shared midpoint and mesh excess passed.")


def displaced_checks():
    # At the multiple root r, take alpha*x-r = j/16 and imaginary shift 1.
    # Compute the real part of (j + 16i)^d by exact complex multiplication.
    for d in range(1, 11):
        signs = []
        for j in range(-256, 257):
            a, b = 1, 0
            for _ in range(d):
                a, b = a*j-b*16, b*j+a*16
            if a:
                signs.append(a > 0)
        assert sum(x != y for x, y in zip(signs, signs[1:])) == d
    print("Displacement of a real root of orders 1 through 10 passed.")


if __name__ == "__main__":
    declaration_checks(paper_checks())
    edge_checks()
    symmetric_checks()
    mesh_checks()
    displaced_checks()

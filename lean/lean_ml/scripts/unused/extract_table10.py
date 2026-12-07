r"""extract_table10.py MAIN_TEX [--plus PLUS] [--check LIST]

Prints the closure roots of the kit: the Lean names of Table 10 of the paper, the table labelled tab:results in the paper
source MAIN_TEX, one per line, followed by the names of the file PLUS, after a header that records the SHA-256 digests
of the source, of the table's tabular block and of PLUS. With --check, the names are compared with those of the file
LIST instead of printed: the check passes when LIST holds the same names, each once and in any order, and otherwise
lists the differences and exits with status 1. It also prints the digests of the source and of the tabular block and
whether they equal those in the header of LIST; they do not decide the check, so that an edit of the paper outside
the names of Table 10 does not fail it.

Rules for Table 10, applied left to right to the column "Lean theorems" of each row, with LaTeX comments removed:
* adjacent pieces \texttt{...} and placeholders $t$ and $j$ form one name template, in which \_ stands for _; a template
  needs a \texttt piece, so a placeholder alone in the text (as in "for the same $t$") is no name;
* a range written in the cell, ($t=$ \texttt{a}, \texttt{b}, ...) or ($t=$ \texttt{a}, ...; $j=1,2,3$), gives the values
  of the placeholders of the templates before it in that cell that have no range yet and whose placeholders it all
  covers (a range without $j$ leaves a template with $j$ to a later range), and is itself no name; a range that
  gives values to no template is an error;
* a template that gets no range in its cell takes the range of the latest earlier template with the same placeholders;
* a template expands with t as the outer and j as the inner index; each name is printed once, in table order.
PLUS lists results that the paper proves in Lean without a row in Table 10, one per line as "LABEL NAME", where LABEL is
the \label of the result in MAIN_TEX and NAME its Lean name; lines starting with # are comments. Each label must occur
exactly once, right after the \begin of its environment, and no name may repeat a name of Table 10.
The script stops with an error if the table label does not occur exactly once, if a row has another number of columns
than the header row, if a range gives values to no template, if a template finds no values for one of its
placeholders, if a result is not a Lean name, or if a line of PLUS breaks the rules above.
"""
import hashlib
import os
import re
import sys

args = sys.argv[1:]
opts = {}
while len(args) > 1 and args[-2] in ("--plus", "--check") and args[-2] not in opts:
    opts[args[-2]] = args[-1]
    args = args[:-2]
if len(args) != 1:
    sys.exit("usage: extract_table10.py MAIN_TEX [--plus PLUS] [--check LIST]")
with open(args[0], "rb") as f:
    raw = f.read()
src = raw.decode("utf-8")
LABEL = "\\label{tab:results}"
if src.count(LABEL) != 1:
    sys.exit("the label tab:results occurs %d times" % src.count(LABEL))
lab = src.index(LABEL)
beg = src.rindex("\\begin{tabular}", 0, lab)
end = src.index("\\end{tabular}", beg) + len("\\end{tabular}")
if end > lab or "\\begin{table" in src[end:lab] or "\\end{table" in src[end:lab]:
    sys.exit("no tabular ends before the label in the same table")
block = src[beg:end]
text = "\n".join(re.sub(r"(?<!\\)((?:\\\\)*)%.*", r"\1", ln) for ln in block.split("\n"))
if text.count("\\toprule") != 1 or text.count("\\bottomrule") != 1 or "\\midrule" not in text:
    sys.exit("the tabular needs one \\toprule, a \\midrule and one \\bottomrule")
mid = text.index("\\midrule")
head = [c.strip() for c in text[text.index("\\toprule") + len("\\toprule"):mid].split("\\\\")[0].split("&")]
if head.count("Lean theorems") != 1:
    sys.exit("the header row has no single column Lean theorems")
col, ncol = head.index("Lean theorems"), len(head)
rows = text[mid + len("\\midrule"):text.index("\\bottomrule")].split("\\\\")
PIECE = r"\\texttt\{([^}]*)\}|\$([tj])\$"
RANGE = r"\(\$t=\$(?P<t>(?:\s*\\texttt\{[^}]*\},?)+)\s*(?:;\s*\$j=(?P<j>[0-9,\s]+)\$)?\)"
TOK = r"(?P<tok>(?:\\texttt\{[^}]*\}|\$[tj]\$)+)"
SCAN = re.compile(RANGE + "|" + TOK)
LEAN = r"[A-Za-z_][A-Za-z0-9_'.]*"
unesc = lambda s: s.replace("\\_", "_")
names, last = [], {}


def emit(template, rng):
    sig = tuple(sorted(set(re.findall(r"\{([tj])\}", template))))
    if sig:
        if rng is None:
            if sig not in last:
                sys.exit("no range for the template %s" % template)
            rng = last[sig]
        last[sig] = rng
    out = [template]
    for ph, vals in zip(("t", "j"), rng or (None, None)):
        if ph in sig:
            if not vals:
                sys.exit("no values of %s for the template %s" % (ph, template))
            out = [o.replace("{%s}" % ph, v) for o in out for v in vals]
    for n in out:
        if not re.fullmatch(LEAN, n):
            sys.exit("not a Lean name: %s" % n)
    names.extend(out)


for k, row in enumerate(rows, 1):
    if not row.strip():
        continue
    cells = row.split("&")
    if len(cells) != ncol:
        sys.exit("table row %d has %d columns, the header row %d" % (k, len(cells), ncol))
    temps, pending = [], []
    for m in SCAN.finditer(cells[col]):
        if m.group("tok") is not None:
            if "\\texttt" in m.group("tok"):
                temps.append(["".join("{%s}" % b if b else unesc(a) for a, b in re.findall(PIECE, m.group("tok"))), None])
                if "{t}" in temps[-1][0] or "{j}" in temps[-1][0]:
                    pending.append(temps[-1])
        else:
            tv = [unesc(x) for x in re.findall(r"\\texttt\{([^}]*)\}", m.group("t"))]
            jv = [x.strip() for x in m.group("j").split(",") if x.strip()] if m.group("j") else None
            took = [p for p in pending if jv or "{j}" not in p[0]]
            if not took:
                sys.exit("table row %d: the range %s gives values to no template" % (k, m.group(0)))
            for p in took:
                p[1] = (tv, jv)
            pending = [p for p in pending if all(p is not q for q in took)]
    for template, rng in temps:
        emit(template, rng)
uniq = list(dict.fromkeys(names))
lines = ["# Closure roots: the Lean names of Table 10 (label tab:results) of the paper source %s, sha256 %s,"
         % (os.path.basename(args[0]), hashlib.sha256(raw).hexdigest()),
         "# tabular block sha256 %s, with the families written out; extracted by extract_table10.py (see its rules)."
         % hashlib.sha256(block.encode("utf-8")).hexdigest()]
plus = []
if "--plus" in opts:
    with open(opts["--plus"], "rb") as f:
        praw = f.read()
    for ln in praw.decode("utf-8").split("\n"):
        if not ln.strip() or ln.startswith("#"):
            continue
        w = ln.split()
        if len(w) != 2 or not re.fullmatch(LEAN, w[1]):
            sys.exit("bad line of %s: %s" % (os.path.basename(opts["--plus"]), ln))
        lb = "\\label{%s}" % w[0]
        if src.count(lb) != 1:
            sys.exit("the label %s occurs %d times" % (w[0], src.count(lb)))
        env = re.search(r"\\begin\{(\w+)\}(?:\[([^\]\n]*)\])?\s*" + re.escape(lb), src)
        if env is None:
            sys.exit("the label %s does not follow the \\begin of an environment" % w[0])
        if w[1] in uniq or w[1] in [p[1] for p in plus]:
            sys.exit("the name %s is already a root" % w[1])
        plus.append((w[0], w[1], env.group(1), env.group(2) or ""))
    lines.append("# Then the results of %s (sha256 %s), which the paper proves in Lean without a row in Table 10."
                 % (os.path.basename(opts["--plus"]), hashlib.sha256(praw).hexdigest()))
lines.append("# %d names of Table 10%s." % (len(uniq), " and %d of the list: %d names" % (len(plus), len(uniq) + len(plus)) if plus else ""))
lines += uniq
for lb, n, e, title in plus:
    lines += ["# %s, %s%s" % (lb, e, " [%s]" % title if title else ""), n]
out = "\n".join(lines) + "\n"
if "--check" not in opts:
    sys.stdout.write(out)
    sys.exit(0)
check = opts["--check"]
with open(check, "rb") as f:
    have = f.read().decode("utf-8")
allnames = uniq + [p[1] for p in plus]
listed = [ln.strip() for ln in have.split("\n") if ln.strip() and not ln.startswith("#")]
hdr = "\n".join(ln for ln in have.split("\n") if ln.startswith("#"))
rec = re.search(r"paper source \S+, sha256 ([0-9a-f]{64})", hdr)
recb = re.search(r"tabular block sha256 ([0-9a-f]{64})", hdr)
cur, curb = hashlib.sha256(raw).hexdigest(), hashlib.sha256(block.encode("utf-8")).hexdigest()
same = lambda r, c: "the list's" if r and r.group(1) == c else "not the list's"
info = "%s sha256 %s (%s), tabular block sha256 %s (%s)" % (os.path.basename(args[0]), cur, same(rec, cur), curb, same(recb, curb))
rep = sorted(set(n for n in listed if listed.count(n) > 1))
if sorted(listed) == sorted(allnames) and not rep:
    print("CHECK PASS: %s holds the %d root names of %s; %s" % (os.path.basename(check), len(allnames), os.path.basename(args[0]), info))
    sys.exit(0)
print("CHECK FAIL: %s does not hold the root names of %s; %s" % (os.path.basename(check), os.path.basename(args[0]), info))
for n in allnames:
    if n not in listed:
        print("only in the extraction: %s" % n)
for n in listed:
    if n not in allnames:
        print("only in %s: %s" % (os.path.basename(check), n))
for n in rep:
    print("repeated in %s: %s" % (os.path.basename(check), n))
sys.exit(1)

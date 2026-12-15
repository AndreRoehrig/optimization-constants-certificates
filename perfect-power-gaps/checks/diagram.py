"""Render two exact intervals as SVG. Run with uv run --no-project checks/diagram.py."""

from html import escape
from pathlib import Path

from verify import pell_pairs, representations, successor

out = Path(__file__).resolve().parents[1] / "pell-gaps.svg"
ink, muted, gray, rule = "#172940", "#40566e", "#7c8fa1", "#c1ced9"
teal, red = "#046957", "#ac4225"
left, right = 92, 1188
s = ['<svg xmlns="http://www.w3.org/2000/svg" width="1280" height="794" viewBox="0 0 1280 794" role="img" aria-labelledby="title desc">',
     '<title id="title">The next perfect power can come before the constructed square</title>',
     '<desc id="desc">For the first Pell pair the gap is 168, much smaller than 2808. The third pair consists of two consecutive perfect powers 20088 apart. Each interval has its own scale.</desc>',
     '<rect width="1280" height="794" rx="12" fill="#f8fafc"/>',
     '<g font-family="DejaVu Sans, sans-serif">']


def label(x, y, text, size=20, color=ink, anchor="start", bold=False):
    weight = 700 if bold else 400
    s.append(f'<text x="{x:.2f}" y="{y}" text-anchor="{anchor}" font-size="{size}" font-weight="{weight}" fill="{color}">{escape(text)}</text>')


def line(x0, y0, x1, y1, color=rule, width=2):
    s.append(f'<path d="M{x0:.2f},{y0} L{x1:.2f},{y1}" stroke="{color}" stroke-width="{width}" fill="none"/>')


def point(pos, y, color, cube=False, r=9):
    if cube:
        s.append(f'<path d="M{pos:.2f},{y-r-3} l{r+3},{r+3} -{r+3},{r+3} -{r+3},-{r+3} Z" fill="{color}"/>')
    else:
        s.append(f'<rect x="{pos-r:.2f}" y="{y-r}" width="{2*r}" height="{2*r}" fill="{color}"/>')


def bracket(x0, x1, y, color, down):
    line(x0, y, x1, y, color, 2)
    for x in (x0, x1):
        line(x, y, x, y + down*10, color, 2)


label(58, 62, "A nearby square needn’t be the next power", 37, bold=True)
label(58, 103, "The upper bound works in both cases. Each interval has its own scale.", 22, muted)
line(58, 134, 1222, 134)
pairs = list(pell_pairs(3))
for k, y0 in [(0, 297), (2, 586)]:
    z, w, a, b, x, y = pairs[k]
    nxt = successor(x)
    def pos(t):
        return left + (t-x)*(right-left)/(y-x)
    label(58, y0-109, f"PELL PAIR {k+1}", 18, teal, bold=True)
    label(226, y0-109, f"z = {z},  w = {w}", 18, muted)
    gap_name = "Constructed difference" if nxt != y else "Constructed difference = actual gap"
    label(640, y0-64, f"{gap_name}   {y-x:,}", 22, ink, "middle", True)
    bracket(left, right, y0-44, ink, 1)
    line(left, y0, right, y0, gray, 3)
    line(left, y0, pos(nxt), y0, teal, 5)
    point(left, y0, red, cube=True)
    point(right, y0, teal if y == nxt else ink)
    label(left, y0+47, f"{a:,}³ = {x:,}", 21, red, bold=True)
    label(right, y0+47, f"{b:,}² = {y:,}", 21, teal if y == nxt else ink, "end", True)
    if k == 0:
        intermediate = {n: reps for n, reps in representations(y).items() if x < n < y}
        assert min(intermediate) == nxt
        for n, reps in intermediate.items():
            point(pos(n), y0, teal if n == nxt else gray, reps[0][1] == 3, 9 if n == nxt else 6)
        bracket(left, pos(nxt), y0+20, teal, -1)
        base = intermediate[nxt][0][0]
        label(left, y0+94, f"Actual gap   {nxt-x:,}", 24, teal, bold=True)
        label(390, y0+94, f"The next power is {base}² = {nxt:,}. There are {len(intermediate)} powers inside the interval.", 20, muted)
        line(58, 434, 1222, 434)
    else:
        assert nxt == y
        label(left, y0+95, "The integer root check finds no intervening perfect power.", 21, muted)
line(58, 715, 1222, 715)
point(78, 755, gray, cube=True, r=6)
label(98, 762, "Cube", 18, muted)
point(221, 755, gray, r=6)
label(242, 762, "Square", 18, muted)
line(365, 755, 416, 755, teal, 5)
label(431, 762, "Gap to the next perfect power", 18, muted)
label(1222, 762, "André Röhrig", 18, muted, "end")
s.append('</g></svg>')
out.write_text("\n".join(s) + "\n", encoding="utf-8")

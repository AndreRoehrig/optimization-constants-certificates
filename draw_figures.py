"""Draw the three proof figures. Run with uv run --no-project draw_figures.py.

Only the Python standard library is needed. The degree supports are read from
verify.py. The two geometry examples use exact fractions. The final SVG screen
coordinates are rounded for display. No image or calculation is used by Lean.
"""
from collections import Counter
from fractions import Fraction as Q
from html import escape
from itertools import combinations, product
from pathlib import Path

from verify import H, terms, require

OUT = Path(__file__).resolve().parent / "figures"
INK, GRAY, HAIR = "#122f43", "#425e70", "#ccdade"
TEAL, RUST, GOLD = "#006e69", "#ad4424", "#ffca52"
WHITE, AQUA, CREAM = "#ffffff", "#d5f0eb", "#fff5d7"


class Figure:
    def __init__(self, height, title, detail, description):
        self.lines = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="1080" '
            f'height="{height}" viewBox="0 0 1080 {height}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="desc">{escape(description)}</desc>',
            f'<rect width="1080" height="{height}" fill="{WHITE}"/>',
            '<g font-family="Liberation Sans, Arial, sans-serif" '
            'stroke-linejoin="round" stroke-linecap="round">',
        ]
        self.text(34, 52, title, 35, bold=True)
        self.text(1046, 51, detail, 22, GRAY, "end")
        self.line((34, 78), (1046, 78), HAIR, 2)

    def text(self, x, y, label, size=22, color=INK, anchor="start", bold=False):
        self.lines.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" '
                          f'font-weight="{700 if bold else 400}" font-size="{size}" '
                          f'fill="{color}">{escape(str(label))}</text>')

    def line(self, a, b, color=HAIR, width=1.4, dash=False):
        style = ' stroke-dasharray="7 7"' if dash else ''
        self.lines.append(f'<line x1="{a[0]}" y1="{a[1]}" x2="{b[0]}" y2="{b[1]}" '
                          f'stroke="{color}" stroke-width="{width}"{style}/>')

    def polygon(self, points, fill, stroke, width=2):
        data = " ".join(f"{x:.3f},{y:.3f}" for x, y in points)
        self.lines.append(f'<polygon points="{data}" fill="{fill}" '
                          f'stroke="{stroke}" stroke-width="{width}"/>')

    def dot(self, pt, radius=9, fill=TEAL, edge=WHITE, width=2):
        self.lines.append(f'<circle cx="{pt[0]}" cy="{pt[1]}" r="{radius}" '
                          f'fill="{fill}" stroke="{edge}" stroke-width="{width}"/>')

    def rect(self, x, y, w, h, color):
        self.lines.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{color}"/>')

    def square(self, x, y, size):
        for i in range(1, 4):
            u = size*i/4
            self.line((x, y+u), (x+size, y+u))
            self.line((x+u, y), (x+u, y+size))
        self.polygon([(x, y), (x+size, y), (x+size, y+size), (x, y+size)], "none", GRAY)
        self.text(x-12, y+size+6, 0, 18, GRAY, "end")
        self.text(x-12, y+6, 1, 18, GRAY, "end")
        self.text(x+size, y+size+23, 1, 18, GRAY, "middle")

        def screen(pt):
            return round(x+float(pt[0])*size, 3), round(y+(1-float(pt[1]))*size, 3)
        return screen

    def save(self, name):
        (OUT / name).write_text("\n".join(self.lines + ["</g>", "</svg>", ""]), encoding="utf-8")


def degrees():
    # Count products before attaching weights and alternating columns.
    rows = [[t[0] for t in terms(j)] for j in range(3)]
    ordinary = Counter(map(sum, product(*rows)))
    control = Counter(map(sum, product(rows[0], rows[2])))
    require([max(row) for row in rows] == [72, 180, 145], "row maxima")
    require(max(control) == H-1 and control[H-1] == 1, "last control product")
    require(ordinary[H] == 576 and control[H] == 0, "target products")
    require(0 in rows[0] and 73 in rows[1] and 145 in rows[2] and 0+73+145 == H,
            "example of an ordinary product")
    f = Figure(556, "Why degree 218 works", "219 positions, counting from zero",
               "Ticks mark possible degrees in each row. With the separate control in row 2, "
               "the largest sum is 72 plus 0 plus 145, or 217. At degree 218 all 576 "
               "products come from the ordinary terms, before signs and cancellation.")
    x = lambda d: 161+3.89*d
    f.rect(round(x(H)-25, 2), 94, 50, 196, CREAM)
    f.line((x(H), 104), (x(H), 254), RUST, 2, True)
    for d in range(0, 181, 30):
        f.line((x(d), 106), (x(d), 253))
        f.text(x(d), 280, d, 20, GRAY, "middle")
    f.text(x(H), 280, H, 22, RUST, "middle", True)
    for i, row in enumerate(rows):
        y = 124+55*i
        f.text(35, y+8, f"Row {i+1}", 24, bold=True)
        f.line((x(0), y), (x(max(row)), y))
        for d in sorted(set(row)):
            f.rect(round(x(d)-1.4, 2), y-14, 2.8, 28, TEAL)
        f.rect(round(x(max(row))+6, 2), y-16, 47, 32, WHITE)
        f.text(round(x(max(row))+12, 2), y+7, max(row), 21, TEAL, bold=True)
    f.dot((x(0), 179), 8, RUST)
    f.rect(173, 160, 111, 36, WHITE)
    f.text(180, 186, "control", 21, RUST, bold=True)
    f.text(35, 280, "Degree", 20, GRAY)
    f.line((34, 311), (1046, 311), HAIR, 2)
    f.text(35, 350, "Products by degree", 25, bold=True)
    f.text(711, 350, "One term from each row", 25, bold=True)
    f.line((676, 335), (676, 525))
    f.rect(554, 368, 82, 155, CREAM)
    f.text(36, 399, "Degree", 21, GRAY)
    f.text(36, 456, "With control", 22, RUST, bold=True)
    f.text(36, 507, "Ordinary", 22, TEAL, bold=True)
    f.line((35, 416), (641, 416))
    for d in range(H-4, H+1):
        at = 595+90*(d-H)
        for y, label, color in [(399, d, INK), (456, control[d], RUST), (507, ordinary[d], TEAL)]:
            f.text(at, y, label, 23, color, "middle", d == H)
    f.text(711, 398, "Last possible control term", 21, GRAY)
    f.text(711, 433, "72 + 0 + 145 = 217", 28, RUST, bold=True)
    f.text(711, 479, "An ordinary term", 21, GRAY)
    f.text(711, 514, "0 + 73 + 145 = 218", 28, TEAL, bold=True)
    f.save("degree-218.svg")
    print(f"Degree {H}: {ordinary[H]} ordinary products, {control[H]} with control.")


def area(a, b, c):
    return abs((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])) / 2


def projection():
    # An exact illustration of the projection step, independent of the sampling law.
    points = {"A": (2, 2, 10), "A′": (3, 3, 15), "B": (9, 3, 12), "C": (3, 9, 12)}
    require(all(0 <= min(u, v) and max(u, v) < 10 <= w < 20
                for u, v, w in points.values()), "box bounds")
    projected = {k: (Q(u, w), Q(v, w)) for k, (u, v, w) in points.items()}
    require(projected["A"] == projected["A′"], "shared ray")
    a, b, c = (points[i] for i in "ABC")
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    triangle = area(*(projected[i] for i in "ABC"))
    require(triangle == Q(abs(det), 2*a[2]*b[2]*c[2]) == Q(3, 20), "area identity")
    f = Figure(649, "From integer columns to points", "Projection onto the unit square",
               "A and A prime are on one ray from the origin and project to (1/5, 1/5). "
               "B and C project to (3/4, 1/4) and (1/4, 3/4). The triangle has area 3/20.")
    f.text(36, 124, "Rays from the origin", 26, bold=True)
    f.text(592, 124, "Divide by the height w", 26, bold=True)
    f.line((548, 105), (548, 620))

    def view(u, v, w):
        return round(float(260+22*u-18*v), 3), round(float(584+6*u+8*v-32*w), 3)

    def cut(k):
        u, v = projected[k]
        return view(10*u, 10*v, 10)

    origin = view(0, 0, 0)
    plane = [view(u, v, 10) for u, v in [(0, 0), (10, 0), (10, 10), (0, 10)]]
    f.polygon(plane, "#f0f7f8", GRAY)
    for u in (2.5, 5, 7.5):
        f.line(view(u, 0, 10), view(u, 10, 10))
        f.line(view(0, u, 10), view(10, u, 10))
    f.polygon([cut(k) for k in "ABC"], CREAM, RUST, 2.5)
    for k in "ABC":
        p = cut(k)
        f.line(origin, p, GRAY, 2.2, True)
        f.line(p, view(*points["A′" if k == "A" else k]), TEAL, 3)
        f.dot(p, 7, WHITE, TEAL, 2.8)
    for k, (dx, dy) in {"A": (17, 0), "A′": (16, 8), "B": (12, -9), "C": (-10, -11)}.items():
        x, y = view(*points[k])
        f.dot((x, y), 10)
        f.text(x+dx, y+dy, k, 24, INK, "start" if dx>0 else "end", True)
    f.text(63, 437, "w = 10", 21, GRAY)
    f.line((119, 414), (156, 364), GRAY, 1.8)
    f.dot(origin, 7, INK)
    f.text(260, 623, "Origin", 22, GRAY, "middle")
    square = f.square(622, 163, 387)
    q = {k: square(pt) for k, pt in projected.items()}
    f.polygon([q[k] for k in "ABC"], CREAM, RUST, 3)
    for k, (dx, dy) in {"A": (0, 38), "B": (19, 7), "C": (0, -21)}.items():
        x, y = q[k]
        if k == "A":
            f.dot(q[k], 15, WHITE, TEAL, 2)
        f.dot(q[k], 10)
        f.text(x+dx, y+dy, "A and A′" if k == "A" else k, 22, INK,
               "start" if dx else "middle", True)
    f.text(815, 619, "Triangle area = 3/20", 26, RUST, "middle", True)
    f.save("projection.svg")
    print(f"Projection: four columns, three points, determinant {det}, area {triangle}.")


def deletion():
    # All coordinates are on the 1/20 grid. Labels here belong to this example only.
    points = dict(zip("ABCDEP", [(3, 2), (13, 6), (18, 12), (11, 16), (4, 14), (8, 9)]))
    coords = {k: (Q(x, 20), Q(y, 20)) for k, (x, y) in points.items()}
    areas = {"".join(t): area(*(coords[i] for i in t)) for t in combinations(points, 3)}
    bad = {t: a for t, a in areas.items() if a < Q(1, 40)}
    kept = {t: a for t, a in areas.items() if "P" not in t}
    require(bad == {"BEP": Q(13, 800), "ADP": Q(14, 800)}, "small triangles")
    require([t for t, a in kept.items() if a <= Q(1, 20)] == ["ABC"]
            and kept["ABC"] == Q(1, 20), "retained minimum")
    f = Figure(646, "One deletion removes two small triangles", "Example cutoff   1/40",
               "BEP and ADP are the only triangles smaller than 1/40. Both contain P. "
               "Once P is deleted, ABC has the smallest area of the remaining ten triangles.")
    f.line((540, 107), (540, 611))
    for left, labels, triples, title, caption in [
        (70, "ABCDEP", ["BEP", "ADP"], "Before   ·   6 points", "2 of 20 triangles below 1/40"),
        (610, "ABCDE", ["ABC"], "After removing P   ·   5 points", "Smallest area   1/20   (ABC)"),
    ]:
        f.text(left+200, 127, title, 26, INK, "middle", True)
        screen = f.square(left, 159, 400)
        for t in triples:
            f.polygon([screen(coords[k]) for k in t], CREAM, "none", 0)
        for t in triples:
            f.polygon([screen(coords[k]) for k in t], "none", RUST, 3.5)
        for k in labels:
            x, y = screen(coords[k])
            if k == "P":
                f.dot((x, y), 19, RUST, WHITE, 3)
            else:
                f.dot((x, y), 17, TEAL)
            f.text(x, y+7, k, 20, WHITE, "middle", True)
        f.text(left+200, 613, caption, 24, RUST if "P" in labels else TEAL, "middle", True)
    f.save("deletion.svg")
    print(f"Deletion: checked all {len(areas)} triangles, retained {len(kept)}, minimum {min(kept.values())}.")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    degrees()
    projection()
    deletion()

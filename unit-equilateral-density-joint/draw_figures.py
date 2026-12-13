"""Regenerate the five SVG plots with `uv run --no-project draw_figures.py` (Python 3.10+).
All input comes from the published certificate. These plots are outside the Lean proof.
"""
import gzip
import json
import math
import re
from decimal import Decimal, localcontext
from html import escape
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
TABLES = json.loads(gzip.decompress((ROOT / 'joint-36-28.json.gz').read_bytes()))
BASE = (ROOT / 'C100a/base.txt').read_text().splitlines()
FIRST = next(i for i, line in enumerate(BASE) if line.startswith('P 64 '))
_, _, SX, SY, _ = BASE[FIRST].split()
assert 1296 * int(SX) == int(BASE[0]) and int(SY) == 3 * int(SX)
SITES = [tuple(map(int, s.split())) for s in BASE[FIRST+1:FIRST+65]]
PENALTIES = {tuple(map(int, sorted(s.split()[2:], key=int))) for s in BASE[FIRST+65:]
             if s.startswith('S ') and len(s.split()) == 5 and int(s.split()[1]) < 0}
assert len(PENALTIES) == 78


def distance_key(p, q):
    """Return (a, b) for the squared distance (a + b sqrt(33)) / 1296."""
    a, b, c, d = (x-y for x, y in zip(p, q))
    return a*a+33*b*b+3*c*c+99*d*d, 2*(a*b+3*c*d)


def plane(p):
    a, b, c, d = p
    return complex(a+b*math.sqrt(33), math.sqrt(3)*(c+d*math.sqrt(33))) / 36


class Configuration:
    def __init__(self, start, count, mapping):
        n = len(mapping)
        self.n = n
        original = set(range(n))
        copy = set(mapping)
        common = sorted(original & copy)
        only = sorted(original - copy)
        # The joint Lean input orders common sites first, then the two wings.
        order = common + only + [mapping[i] for i in only]
        assert sorted(order) == list(range(count))
        ids = {i: start + k for k, i in enumerate(order)}
        self.exact = {i: SITES[ids[i]] for i in range(count)}
        assert len(set(self.exact.values())) == count
        self.pos = {i: plane(q) for i, q in self.exact.items()}
        self.kind = {i: 'shared' if i in common else 'first' if i < n else 'second'
                     for i in self.pos}
        for i, j in combinations(range(n), 2):
            assert self.dist(i, j) == self.dist(mapping[i], mapping[j])
        if n == 25:
            # The reflection fixes two sites and reverses orientation.
            assert mapping[6] == 6 and mapping[10] == 10 and mapping[0] != 0
            unit = self.pos[6] - self.pos[10]
            self.view = {i: (z-self.pos[6]) * 1j * abs(unit) / unit
                         for i, z in self.pos.items()}
            assert all(abs(self.view[mapping[i]] + self.view[i].conjugate()) < 1e-12
                       for i in range(n))
        else:
            for i, j in enumerate(mapping):
                assert all(a+b == c+d for a, b, c, d in zip(
                    self.exact[i], self.exact[j], self.exact[0], self.exact[2]))
            center = (self.pos[0]+self.pos[2])/2
            self.view = {i: z-center for i, z in self.pos.items()}
        self.edges = {e for e in combinations(self.pos, 2) if self.dist(*e) == (1296, 0)}
        self.tri = {t for t in combinations(self.pos, 3)
                    if all(e in self.edges for e in combinations(t, 2))}
        self.cross = {t for t in self.tri if not set(t) <= copy and not set(t) <= original}
        assert {tuple(sorted(ids[i] for i in t)) for t in self.tri} == {
            t for t in PENALTIES if all(start <= k < start+count for k in t)}
        assert (len(common), len(self.edges), len(self.tri), len(self.cross)) == (
            (14, 104, 48, 8) if n == 25 else (10, 77, 30, 6))
        print(f'{count} sites, {len(self.edges)} unit segments, {len(self.tri)} unit '
              f'triangles, {len(self.cross)} involving both copies.')

    def dist(self, i, j):
        return distance_key(self.exact[i], self.exact[j])


X = Configuration(0, 36, TABLES['map'])
D = Configuration(36, 28, TABLES['twin']['map'])
MATCHES = [t for t in TABLES['shared'] if t['type'] == 'XD']
assert len(MATCHES) == 80
for table in MATCHES:
    for (i, j), (k, l) in combinations(table['map'], 2):
        assert X.dist(i, k) == D.dist(j, l)
LONG = [t for t in MATCHES if len(t['map']) == 11]
assert len(LONG) == 2

# Plain SVG primitives work in GitHub's light and dark modes.
INK, GRAY, HAIR = '#122f43', '#425e70', '#ccdade'
TEAL, ORANGE, GOLD = '#006e69', '#ad4424', '#ffca52'
RUST, WHITE, SLATE = '#ae440b', '#ffffff', '#577387'
AQUA, CREAM = '#bee9de', '#fff6e1'


def xy(z):
    return f'{z.real:.3f},{z.imag:.3f}'


class Figure:
    def __init__(self, h, title, description):
        self.lines = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="1080" '
            f'height="{h}" viewBox="0 0 1080 {h}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="desc">{escape(description)}</desc>',
            f'<rect width="1080" height="{h}" fill="{WHITE}"/>',
            '<g font-family="Liberation Sans, Arial, sans-serif" '
            'stroke-linecap="round" stroke-linejoin="round">']
        self.add = self.lines.append

    def save(self, name):
        (ROOT / (name + '.svg')).write_text('\n'.join(self.lines + ['</g>', '</svg>', '']))

    def text(self, x, y, s, size=21, color=INK, bold=False, anchor='start'):
        self.add(f'<text x="{x:.3f}" y="{y:.3f}" text-anchor="{anchor}" '
                 f'font-size="{size}" font-weight="{700 if bold else 400}" '
                 f'fill="{color}">{escape(str(s))}</text>')

    def path(self, points, stroke, width=1, fill='none', extra='', close=False):
        data = 'M' + ' L'.join(xy(z) for z in points) + (' Z' if close else '')
        self.add(f'<path d="{data}" fill="{fill}" stroke="{stroke}" '
                 f'stroke-width="{width}" {extra}/>')

    def line(self, a, b, stroke, width=1, extra=''):
        self.path((a, b), stroke, width, extra=extra)

    def circle(self, z, r, fill, stroke='none', width=0):
        self.add(f'<circle cx="{z.real:.3f}" cy="{z.imag:.3f}" r="{r}" '
                 f'fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')

    def rect(self, x, y, w, h, color, r=0, stroke='none', width=0):
        self.add(f'<rect x="{x:.3f}" y="{y:.3f}" width="{w:.3f}" height="{h:.3f}" '
                 f'rx="{r}" fill="{color}" stroke="{stroke}" stroke-width="{width}"/>')

    def heading(self, title, detail):
        self.text(34, 53, title, 34, INK, True)
        self.text(1045, 51, detail, 22, GRAY, anchor='end')
        self.line(34+79j, 1046+79j, HAIR, 1.8)

    def node(self, z, kind, label=None, r=19):
        if kind == 'second':
            self.rect(z.real-r, z.imag-r, 2*r, 2*r, ORANGE, 6, WHITE, 2.5)
        elif kind == 'shared':
            self.circle(z, r+1, WHITE)
            self.circle(z, r-2, WHITE, INK, 2.7)
        else:
            self.circle(z, r, TEAL, WHITE, 2.5)
        if label is not None:
            self.text(z.real, z.imag+6.6, label, 19, INK if kind == 'shared' else WHITE,
                      True, 'middle')


def fit(points, center, width, height):
    def bounds(f):
        v = [f(p) for p in points.values()]
        return min(v), max(v)
    a, b = bounds(lambda z: z.real)
    c, d = bounds(lambda z: z.imag)
    mid = complex(a+b, c+d) / 2
    scale = min(width/(b-a), height/(d-c))
    return lambda z: center + scale * (z-mid).conjugate()


def union(config, example, name):
    assert example in config.cross
    first = config is X
    n = len(config.pos)
    title = 'Reflecting 25 points' if first else 'Turning 19 points through 180°'
    description = (f'The union has {n} sites. Teal disks belong only to the first copy, '
                   'orange squares only to the second. Outlined circles are shared. '
                   f'The highlighted unit triangle {example} needs both copies.')
    fig = Figure(720, title, description)
    fig.heading(title, f'{n} sites   /   {len(config.edges)} unit edges   /   {len(config.tri)} triangles')
    fig.line(701+106j, 701+687j, HAIR, 1.5)
    transform = fit(config.view, 350+400j, 594, 544)
    pts = {i: transform(z) for i, z in config.view.items()}
    assert min(abs(a-b) for a, b in combinations(pts.values(), 2)) > 43
    z = transform(0)
    for i, k in sorted(config.edges):
        fig.line(pts[i], pts[k], SLATE, 2.05, 'stroke-opacity="0.56"')
    if first:
        fig.line(z.real+101j, z.real+699j, '#6647a4', 3, 'stroke-dasharray="9 7"')
    else:
        fig.line(pts[0], pts[2], '#6647a4', 3, 'stroke-dasharray="9 7"')
        fig.circle(z, 12, WHITE, '#6647a4', 2.5)
        fig.circle(z, 5, '#6647a4')
    def highlight(p):
        fig.path([p[i] for i in example], RUST, 4.3, GOLD, 'fill-opacity="0.44"', True)
    highlight(pts)
    for i in pts:
        fig.node(pts[i], config.kind[i], i)
    fig.text(735, 133, f'{config.n} + {config.n} − {2*config.n-n} = {n} sites', 28, INK, True)
    for k, (kind, label) in enumerate([('first','First copy only'), ('shared','In both copies'),
                                        ('second','Second copy only')]):
        y = 185+46*k
        fig.node(749+1j*(y-7), kind, r=12)
        fig.text(778, y, label, 22)
        fig.text(1040, y, list(config.kind.values()).count(kind), 22, INK, True, 'end')
    fig.line(737+320j, 762+320j, '#6647a4', 3, 'stroke-dasharray="8 6"')
    if not first:
        fig.circle(749+320j, 5, '#6647a4')
    fig.text(778, 327, 'Axis through 6 and 10' if first else 'Center between 0 and 2', 21)
    fig.line(735+357j, 1043+357j, HAIR, 1.6)
    fig.text(735, 400, 'One new unit triangle', 25, INK, True)
    group = {i: config.view[i] for i in example}
    small = fit(group, 888+521j, 211, 151)
    inset = {i: small(z) for i, z in group.items()}
    highlight(inset)
    for i in example:
        fig.node(inset[i], config.kind[i], i)
    fig.text(888, 656, f'{len(config.cross)} of the {len(config.tri)} triangles', 22, RUST, True, 'middle')
    fig.text(888, 684, 'require both copies.', 22, GRAY, anchor='middle')
    fig.save(name)


def band(point):
    """Paint when floor(y / (sqrt(3)/2) + 13/12) is even, using integers."""
    _, _, c, d = point
    r = 132*d*d
    root = math.isqrt(r)
    if d < 0:
        root = -root - int(root**2 != r)
    return (2*c + root + 39)//36


def match(number, table):
    # Align the two ordered lists by the isometry determined by the first two
    # points and a choice of orientation. The distance check above is exact.
    a, b = zip(*table['map'])
    left = [X.pos[i] for i in a]
    right = [D.pos[i] for i in b]
    for reflect in (False, True):
        q = [w.conjugate() if reflect else w for w in right]
        unit = (left[1]-left[0]) / (q[1]-q[0])
        assert abs(abs(unit)-1) < 1e-12
        aligned = [left[0]+unit*(z-q[0]) for z in q]
        if all(abs(v-w) < 1e-12 for v, w in zip(left, aligned)):
            break
    else:
        raise ValueError('Not congruent')
    edges = [(i, j) for i, j in combinations(range(11), 2)
             if X.dist(a[i], a[j]) == (1296, 0)]
    assert len(edges) == 19
    painted = [band(X.exact[i]) % 2 == 0 for i in a]
    assert all(any(band(X.exact[i]) % 2 for i in t) for t in X.tri)
    mask = sum(int(bit) << k for k, bit in enumerate(painted))
    pay = table['pay'][mask]
    assert (mask, pay) == ((219, -336278533), (282, -1135178881))[number-1]
    print(f'Match {number}, index {mask}, {sum(painted)} painted, transfers {pay}, {-pay}.')
    scale = 170
    h = math.sqrt(3)/2
    middle = (complex(min(v.real for v in left), min(v.imag for v in left)) +
              complex(max(v.real for v in left), max(v.imag for v in left))) / 2
    height = math.ceil(scale * (max(v.imag for v in left)-min(v.imag for v in left)))+78
    top, width = 140, 492
    bottom = top+height
    title = ('First' if number == 1 else 'Second') + ' match of 11 sites'
    fig = Figure(bottom+142, title,
                 f'Congruent subsets of the 25-point and 19-point configurations on '
                 f'the same stripes. {sum(painted)} of eleven sites are painted. '
                 f'The table adds {pay} on the left and {-pay} on the right.')
    fig.heading(title, '55 equal distances   /   19 unit edges')
    for side, (ids, sites, label) in enumerate((
            (a, left, 'Röhrig  ·  25-point labels'),
            (b, aligned, 'Du  ·  19-point labels'))):
        x = 34 + 520*side
        center = complex(x+width/2, top+height/2)
        pts = [center + scale*(z-middle).conjugate() for z in sites]
        fig.text(center.real, 119, label, 24, INK, True, 'middle')
        fig.rect(x, top, width, height, CREAM)
        zero = center.imag+scale*(middle.imag+13*h/12)
        for k in range(math.floor((zero-bottom)/(scale*h)),
                       math.ceil((zero-top)/(scale*h))):
            y = zero-(k+1)*scale*h
            if k % 2 == 0:
                lo, hi = max(y, top), min(y+scale*h, bottom)
                if hi > lo:
                    fig.rect(x, lo, width, hi-lo, AQUA)
        fig.rect(x, top, width, height, 'none', stroke=HAIR, width=1.5)
        for i, j in edges:
            fig.line(pts[i], pts[j], SLATE, 2.6)
        for v, label, on in zip(pts, ids, painted):
            row = (zero-v.imag)/(scale*h)
            assert (math.floor(row) % 2 == 0) == on
            assert abs(row-round(row))*scale*h > 20
            fig.node(v, 'first' if on else 'shared', label, 20)
        term = pay if not side else -pay
        signed = ('−' if term < 0 else '+') + f'{abs(term):,}'
        fig.text(center.real, bottom+43, f'Table term   {signed}', 27, INK, True, 'middle')
    fig.line(34+1j*(bottom+70), 1046+1j*(bottom+70), HAIR, 1.5)
    y = bottom+114
    fig.node(51+1j*(y-7), 'first', r=13)
    fig.text(76, y, 'Painted', 22)
    fig.node(211+1j*(y-7), 'shared', r=13)
    fig.text(236, y, 'Empty', 22)
    fig.text(1046, y, f'{sum(painted)} of 11 sites painted   /   50% of the plane', 22,
             GRAY, anchor='end')
    fig.save(f'match-{number}')


def spectrum():
    """Plot samples only. The separate Lean argument covers every frequency."""
    rows = (ROOT/'C100a/weights.txt').read_text().splitlines()
    constants = (ROOT/'C100aNative/Check.lean').read_text()
    def get(key):
        return int(re.search(rf'def {key} : Int := (-?\d+)', constants).group(1))
    G, A = get('G'), get('A')
    terms = [tuple(map(int, s.split()[1:])) for s in rows[1:]]
    assert len(terms) == 128 and sum(w for a, b, w in terms) == G

    with localcontext() as ctx:
        # Taylor series in x = (r t / 2)^2. Extra precision allows for
        # cancellation near the largest plotted argument (r t < 110).
        ctx.prec = 90
        eps = Decimal('1e-28')
        def j0(x):
            total = term = Decimal(1)
            for k in range(1, 300):
                term = -term*x/(k*k)
                total += term
                if k*k > x and abs(term) < eps:
                    return total
            raise ArithmeticError('series too short')

        root = Decimal(33).sqrt()
        data = [((a+b*root)/(4*int(rows[0])), w) for a, b, w in terms]
        assert min(r for r, w in data) > 0 and max(r for r, w in data)*32**2 < 55**2
        def gap(t):
            return float(sum(w*j0(r*t*t) for r, w in data) - A)
        overview = [(i/20, gap(Decimal(i)/20)/1e42) for i in range(641)]
        detail = [(i/4000, gap(Decimal(i)/4000)/1e34) for i in range(14880, 15001)]
    assert all(0 < y < 1.5 for _, y in overview) and all(0 < y < 55 for _, y in detail)
    assert abs(overview[0][1] - (G-A)/1e42) < 1e-14
    print('First dip, smallest plotted close-up sample (t, gap / 10^34):', min(detail, key=lambda v: v[1]))
    title = 'The Fourier inequality'
    fig = Figure(530, title,
                 'Sampled differences between the weighted Bessel sum and its certified '
                 'lower bound. The right panel enlarges the dip near 3.735.')
    fig.heading(title, '128 distances   /   Bessel sum H(t)')
    fig.line(674+110j, 674+445j, HAIR, 1.5)
    for close, points in enumerate((overview, detail)):
        x0, x1 = (739, 1021) if close else (82, 635)
        top, bottom = 166, 400
        ymax = 55 if close else 1.5
        ticks = [0, 10, 20, 30, 40, 50] if close else [0, 0.5, 1, 1.5]
        labels = [3.72, 3.73, 3.74, 3.75] if close else range(0, 33, 4)
        a, b = points[0][0], points[-1][0]
        def project(t, y):
            return complex(x0+(x1-x0)*(t-a)/(b-a), bottom-(bottom-top)*y/ymax)
        fig.text(x0-26, 128, 'First dip' if close else 'Gap above the certified floor',
                 24, INK, True)
        fig.text(x1+8, 128, '(H − A) / 10³⁴' if close else '(H − A) / 10⁴²',
                 21, GRAY, anchor='end')
        for tick in ticks:
            z = project(a, tick)
            fig.line(z, project(b, tick), HAIR, 1.5)
            fig.text(x0-12, z.imag+6, tick, 19, GRAY, anchor='end')
        for tick in labels:
            z = project(tick, 0)
            fig.line(z, z+6j, GRAY, 1.6)
            fig.text(z.real, bottom+33, tick, 19, GRAY, anchor='middle')
        coords = [project(t, y) for t, y in points]
        fig.path([project(a, 0)] + coords + [project(b, 0)], 'none', 0, AQUA,
                 'fill-opacity="0.52"', True)
        fig.path(coords, TEAL, 3.6)
        fig.line(project(a, 0), project(b, 0), RUST, 2.6, 'stroke-dasharray="9 6"')
        mark = min((p for p in points if 3.72 <= p[0] <= 3.76), key=lambda p: p[1])
        center = project(*mark)
        if not close:
            fig.circle(center, 13, 'none', RUST, 2.7)
        else:
            fig.circle(center, 6, RUST, WHITE, 2)
        fig.text((x0+x1)/2, 469, 'Frequency t', 20, INK, anchor='middle')
    fig.line(38+505j, 84+505j, TEAL, 3.5)
    fig.text(98, 512, 'Sampled gap', 21, INK)
    fig.line(298+505j, 344+505j, RUST, 2.6, 'stroke-dasharray="9 6"')
    fig.text(358, 512, 'Certified floor', 21, INK)
    fig.text(1044, 512, 'Close-up from t = 3.72 to 3.75', 19, GRAY, anchor='end')
    fig.save('spectrum')


if __name__ == '__main__':
    union(X, (0, 1, 33), 'reflection')
    union(D, (1, 9, 24), 'half-turn')
    for k, table in enumerate(LONG, start=1):
        match(k, table)
    spectrum()

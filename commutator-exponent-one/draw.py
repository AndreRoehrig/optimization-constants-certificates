"""Generate cycles.svg with uv run --no-project draw.py. Standard library."""
from math import hypot
from pathlib import Path
from xml.sax.saxutils import escape

ink, grey, blue, ochre = "#152b40", "#435972", "#126391", "#b04720"
svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1140" height="650" '
       'viewBox="0 0 1140 650" role="img" aria-labelledby="title desc">',
       '<title id="title">Directed cycles and overlapping blocks</title>',
       '<desc id="desc">Three cycles share a single forward path. Each vertex '
       'is a center in one partition and a noncentral point in the other.</desc>',
       '<rect width="1140" height="650" fill="#fcfcfa"/>',
       '<g font-family="DejaVu Sans, sans-serif">']
add = svg.append


def text(x, y, value, size=18, color=ink, weight=400, anchor="middle"):
    add(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" '
        f'font-weight="{weight}" text-anchor="{anchor}">{escape(value)}</text>')


def dot(x, y, r=9, fill="white", stroke=ink):
    add(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{fill}" '
        f'stroke="{stroke}" stroke-width="3"/>')


def arrow(a, b, closing=False, bend=0):
    x, y = a
    dx, dy = b[0]-x, b[1]-y
    length = hypot(dx, dy)
    x1, y1 = x + dx/2 - bend*dy/length, y + dy/2 + bend*dx/length
    col = ochre if closing else blue
    dash = ' stroke-dasharray="7 5"' if closing else ""
    add(f'<path d="M{x:.2f},{y:.2f} Q{x1:.2f},{y1:.2f} {b[0]:.2f},{b[1]:.2f}" '
        f'fill="none" stroke="{col}" stroke-width="3"{dash}/>')
    mx, my = x+dx/2-bend*dy/length/2, y+dy/2+bend*dx/length/2
    px, py = dx/length, dy/length
    pts = [(mx+9*px, my+9*py), (mx-7*px+7*py, my-7*py-7*px),
           (mx-7*px-7*py, my-7*py+7*px)]
    add('<polygon points="' + " ".join(f"{a:.2f},{b:.2f}" for a, b in pts)
        + f'" fill="{col}"/>')


add('<path d="M561 28 V618" stroke="#c6d1da" stroke-width="1.5"/>')
text(280, 48, "One arm of a block", 26, weight=700)
text(280, 83, "For K = 3 the same path supports three cycles.", 18, grey)
xs = [75,215,355,495]
for left, right in zip(xs,xs[1:]):
    arrow((left,301),(right,301))
for j, bend in enumerate((102, -224, 318), 1):
    arrow((xs[j],301),(75,301),True,bend)
    text(186 if j == 1 else (75+xs[j])//2, 301-bend/2+(-16 if bend > 0 else 31),
         f"Order {j+1}", 17, ochre, 700)
for j, x in enumerate(xs):
    dot(x,301,20,ink if j == 0 else "white")
    text(x,307, str(j) if j else "c", 18, ink if j else "white", 700)
text(285,496, "Each number is the depth on this arm.", 17,grey)
arrow((53,535),(107,535))
text(119,541, "Weight 1", 17, blue, 600,"start")
arrow((269,535),(323,535),True)
text(335,541, "Return edge",17,ochre,600,"start")
text(280,593, "Closing the path at depth j first changes", 17, grey)
text(280,619, "the diagonal coefficient of order j + 1.",17,grey)

text(846,48,"One vertex, two roles",26,weight=700)
text(846,83,"The same vertex y occurs in both partitions.",18,grey)
for j, (top, label, color, bg) in enumerate(((115,"Block of v",blue,"#e8f3f8"),
                                              (346,"Block of w",ochre,"#fcf0e8"))):
    add(f'<rect x="610" y="{top}" width="478" height="189" rx="18" '
        f'fill="{bg}" stroke="{color}" stroke-width="2"/>')
    text(635,top+34,label,18,color,700,"start")
    text(1063,top+34,"y is on an arm" if j == 0 else "y is the center",
         17,ink,400,"end")
    cx,cy = (700,top+117) if j == 0 else (851,top+117)
    for sign in (-1,0,1):
        if j:
            direction, side = [(-1,-1),(-1,1),(1,0)][sign+1]
            points = [(cx+direction*67*r,cy+side*17*r) for r in range(4)]
        else:
            points = [(cx+75*r,cy+sign*18*r) for r in range(4)]
        for a,b in zip(points,points[1:]):
            add(f'<path d="M{a[0]} {a[1]} L{b[0]} {b[1]}" stroke="{color}" stroke-width="2"/>')
        for x,y in points[1:]:
            if 620 < x < 1078:
                dot(x,y,7,"white",color)
    if j == 0:
        dot(cx,cy,25,ink)
        text(cx,cy+6,"p(y)",17,"white",700)
        cx = 850
    dot(cx,cy,19,"#f9d374")
    text(cx,cy+6,"y",18,ink,700)
add('<path d="M850 282 V442" stroke="#9e7515" stroke-width="2" stroke-dasharray="4 6"/>')
text(850,577,"Every block has M arms. Only a few are shown.",17,grey)
text(850,609,"The correction reaching y has at most half",17,grey)
text(850,631,"the magnitude of the adjustment at p(y).",17,grey)
add('</g></svg>')
Path(__file__).with_name("cycles.svg").write_text("\n".join(svg)+"\n", encoding="utf-8")

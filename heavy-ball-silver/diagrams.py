"""Recreate the C35b SVGs with uv run --no-project diagrams.py (standard library)."""
from math import sqrt
from pathlib import Path
from html import escape

from audit import example

DEST = Path(__file__).parent / "figures"
DEST.mkdir(exist_ok=True)
INK, GREY, LINE = "#132D3B", "#465F6A", "#D4DEDF"
TEAL, RED, GOLD = "#007976", "#A3372D", "#FCDE9D"
W, H = 1120, 550


class Drawing:
    def __init__(self, number, title, desc):
        self.text = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" '
                     f'viewBox="0 0 {W} {H}" role="img" aria-labelledby="title desc">',
                     f'<title id="title">{escape(title)}</title><desc id="desc">{escape(desc)}</desc>',
                     f'<rect width="{W}" height="{H}" fill="#FDFCF8"/>',
                     '<g font-family="DejaVu Sans, sans-serif">']
        self.label(40, 40, number, TEAL, 15, 700)
        self.label(40, 83, title, INK, 30, 700)

    def label(self, x, y, text, color=INK, size=16, weight=400, anchor="start"):
        self.text.append(f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" '
                         f'font-size="{size}" font-weight="{weight}" fill="{color}">{escape(text)}</text>')

    def line(self, points, color=LINE, width=1.3, dash=False):
        coords = " ".join(f"{x:.2f},{y:.2f}" for x, y in points)
        attr = ' stroke-dasharray="5 6"' if dash else ''
        self.text.append(f'<polyline points="{coords}" fill="none" stroke="{color}" '
                         f'stroke-width="{width}" stroke-linejoin="round" stroke-linecap="round"{attr}/>')

    def dot(self,x,y,color,r=5):
        self.text.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}"/>')

    def save(self, name):
        (DEST / name).write_text("\n".join(self.text + ['</g></svg>','']),encoding="utf8")


def projection():
    D, _, _, path, _ = example(2)
    pts = [(p/D, q/D) for p,q,_,_ in path]
    d = Drawing("01     /     STAGGERED LAUNCHES", "How to tell the two passes apart",
                "Two scalar launches six nodes apart. The first reaches nearly the same height"
                " at nodes 20 and 81, while the second separates the two samples.")
    d.label(44,125,"Height above zero",INK,17,700)
    d.label(675,125,"The two heights together",INK,17,700)
    sx = lambda t: 77+4.91*t
    sy = lambda v: 423-7.75*v
    xy = lambda p,q: (752+7.75*p,sy(q))
    for val in (0,10,20,30):
        d.line([(77,sy(val)),(sx(107),sy(val))])
        d.label(65,sy(val)+5,str(val),GREY,14,400,"end")
        d.line([xy(0,val),xy(34,val)])
        d.line([xy(val,0),xy(val,34)])
        d.label(741,sy(val)+5,str(val),GREY,14,400,"end")
        d.label(xy(val,0)[0],445,str(val),GREY,14,400,"middle")
    for i in (0,20,40,60,81,100):
        x=sx(i)
        d.line([(x,160),(x,423)],RED if i in (20,81) else LINE,1.1,True)
        d.label(x,445,str(i),RED if i in (20,81) else GREY,15,600,"middle")
    for a, color in enumerate((INK,TEAL)):
        d.line([(sx(i),sy(p[a])) for i,p in enumerate(pts)],color,3.5)
    d.line([(637,128),(637,471)],LINE)
    d.line([xy(p,q) for p,q in pts],TEAL,3.4)
    for i,name,dx,dy in ((20,"20",19,13),(81,"81",-37,-8)):
        p,q = pts[i]
        d.dot(sx(i),sy(p),INK,5)
        d.dot(sx(i),sy(q),TEAL,5)
        x,y = xy(p,q)
        d.dot(x,y,RED,5)
        d.label(x+dx,y+dy,name,RED,16,700)
    d.label(88,475,"Node",GREY,15,600)
    d.line([(262,469),(289,469)],INK,4)
    d.label(299,475,"First launch",INK,15,600)
    d.line([(425,469),(452,469)],TEAL,4)
    d.label(462,475,"Delayed launch",TEAL,15,600)
    d.label(763,159,"Delayed",TEAL,14,600)
    d.label(960,469,"First",INK,14,600)
    d.label(44,511,"At nodes 20 and 81 the first height nearly repeats. The second height distinguishes the samples.",INK,17)
    d.label(44,536,"Each point comes from the exact finite example with L = 2. The second launch is delayed by six nodes.",GREY,15)
    d.save("launches.svg")


def transfer():
    D, B, C, path, _ = example(2)
    b,c = -path[-1][2],-path[-1][3]
    Q = sqrt(B/C)
    # The physical frame is the one in Section 3 of the proof. Only plotting uses floats.
    states = [(D*(v+w+b+c)/C, (D*(b+c)-b*v-c*w)/C/Q) for _,_,v,w in path]
    assert states[0] == (1,0) and states[-1][0] == 0 and abs(states[-1][1]-Q)<1e-12
    d = Drawing("02     /     VELOCITY TRANSFER", "The incoming coordinate comes to rest",
                "Projections of the physical velocity in the example with L = 2."
                " The incoming component falls to zero while the outgoing one rises above one.")
    d.label(45,129,"Velocity along each axis",INK,17,700)
    sx = lambda t: 86+630*t/107
    sy = lambda v: 418-228*v
    for v in (0,.25,.5,.75,1):
        y=sy(v)
        d.line([(86,y),(716,y)])
        d.label(73,y+5,f"{v:g}",GREY,15,400,"end")
    for t in (0,20,40,60,80,100):
        x=sx(t)
        d.line([(x,178),(x,418)],LINE,1,True)
        d.label(x,445,str(t),GREY,15,400,"middle")
    d.label(395,472,"Node",GREY,15,400,"middle")
    for i,col in [(0,INK),(1,TEAL)]:
        points=[]
        for t,row in enumerate(states):
            if t:
                points.append((sx(t-1),sy(row[i])))
            points.append((sx(t),sy(row[i])))
        d.line(points,col,3.6)
        d.dot(*points[-1],col)
    d.label(102,173,"Incoming",INK,15,700)
    d.label(590,173,"Outgoing",TEAL,15,700)
    d.line([(765,123),(765,472)],LINE)
    d.label(804,158,"FINAL SPEED",GREY,15,700)
    d.label(801,217,f"{Q:.8f}",TEAL,37,700)
    d.label(804,249,"Starting speed  1",GREY,17)
    d.label(804,306,"Exact check",INK,17,700)
    d.label(804,341,"Q > 1 + 1/40,000",INK,20,700)
    d.label(804,390,"The gain is too",GREY,17)
    d.label(804,415,"small to see at the",GREY,17)
    d.label(804,440,"scale of this plot.",GREY,17)
    d.label(45,515,"Two projections of the three-dimensional motion. The auxiliary component also ends at zero.",INK,16)
    d.save("transfer.svg")


if __name__ == "__main__":
    projection()
    transfer()

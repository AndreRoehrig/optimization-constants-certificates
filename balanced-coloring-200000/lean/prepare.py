"""Prepare a local dependency from Sneiderman's public source at a pinned revision.
Read only the selected Lean source files and verify their hashes before processing.
"""
import hashlib
import io
import sys
from pathlib import Path
import tarfile
import urllib.request

REV = "e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d"
URL = "https://codeload.github.com/Robby955/erdos-617-fixed-cases/tar.gz/" + REV
root = Path(__file__).resolve().parent
dst = root / "Cutoff298"
dst.mkdir(exist_ok=True)
if len(sys.argv)>1:
    src = Path(sys.argv[1])
    def raw(name):
        return (src / (name + ".lean")).read_text()
else:
    with urllib.request.urlopen(URL) as web:
        tar = tarfile.open(fileobj=io.BytesIO(web.read()))
    def raw(name):
        return tar.extractfile(f"erdos-617-fixed-cases-{REV}/cutoff-2980000/Cutoff298/{name}.lean").read().decode()

digests = {line.split()[1]:line.split()[0] for line in (root/"inputs.sha256").read_text().splitlines()}

def read(name):
    source = raw(name)
    if hashlib.sha256(source.encode()).hexdigest() != digests[name+".lean"]:
        raise ValueError(f"Unexpected contents of {name}.lean")
    return source

def emit(name, text):
    text = "\n".join(l for l in text.splitlines() if not l.startswith("#print")) + "\n"
    path = dst / (name + ".lean")
    if not path.exists() or path.read_text() != text:
        path.write_text(text)

for name in ("Erdos617","Pivot","Supports","CaseACost","CaseATuran","CaseACharge","CaseAChoice"):
    emit(name,read(name))

# The constants in the partition argument are chosen in partition.md.
for kind in ("Partition","Parts","Reinsert"):
    name="CaseA"+kind
    s=read(name)
    for old,new in [("5.5","6.1"),("4.4","4.5"),("2.75","3.05"),("2.4","2.5"),
                    ("0.95","0.93"),("0.8","0.738"),("2.17","2.18"),
                    ("1.04","1.043"),("k+0.04","k+0.043")]:
        s=s.replace(old,new)
    s=s.replace("0.043","SIZE").replace("0.04","0.068").replace("SIZE","0.043")
    emit(name,s)

def extract(name, imports, ranges):
    lines=read("CaseA"+name).splitlines()
    content="\n".join("\n".join(lines[i-1:j]) for i,j in ranges)
    return ("module\n" + "".join("public import Cutoff298.CaseA"+f+"\n" for f in imports)
        +"\n@[expose] public section\nopen Davis617 Finset Erdos617.ColoredLists\nopen scoped Classical\nnoncomputable section\nnamespace CaseA.Model\n"
        +content+"\nend CaseA.Model\nend\n")

emit("CaseAContact",read("CaseAContact").split("lemma Model.join")[0].replace("public import Cutoff298.CaseANumeric","").rstrip().split("/-- Add cliques")[0]+"\nend\nend CaseA\n")
emit("CaseAConflict",read("CaseAConflict"))
emit("CaseAMark",extract("Mark",["Cost"],[(14,23)]))
emit("CaseAArrive",extract("Arrive",["Contact"],[(13,40)]))
emit("CaseAMass",extract("Mass",["Arrive","Mark","Conflict"],[(17,103)]).replace("2980000","200000"))
emit("CaseAMove",extract("Move",["Mass"],[(13,74),(123,134)]).replace("theorem minimize","theorem minimize {U : ℝ}").replace("0.017536","U"))
emit("CaseAWitness",extract("Witness",["Move"],[(14,32)]))
emit("CaseADouble",extract("Double",["Witness"],[(13,37)]))
emit("CaseABlocking",extract("Blocking",["Double"],[(14,48)]))

# Generalize the pair and allocation lemmas over the thresholds in Setup.
def lines(name,i,j):
    return '\n'.join(read("CaseA"+name).splitlines()[i-1:j])+'\n'

s=lines("Recover",16,29)
s=s.replace("theorem light_pair","theorem light_pair (u : Setup)").replace("1/2980000","eps")
s=s.replace("≤ a)","≤ u.a)").replace("≤ g","≤ u.g").split("  unfold a")[0]
s+="  linarith only [a1,z,small,b,tiny,u.gl]\n\n"
s+='variable [Fintype V]\n'
s+=lines("Double",39,92).split("  unfold g")[0].replace("theorem double_light","theorem double_light (u : Setup)").replace("0.016849","u.w").replace("≤ g","≤ u.g")
s+="  linarith only [up, u.gs, mul_le_mul t.1 t.2 u.wp.le (u.wp.le.trans t.1)]\n\n"
s+=lines("Allocation",17,26)
a=lines("Allocation",27,93)
a=(a.replace("structure Light","structure Light (u : Setup)").replace("structure Pools","structure Pools (u : Setup)")
 .replace("≤ a","≤ u.a").replace("≤ g","≤ u.g").replace("0.011631","u.m").replace("0.016849","u.w")
 .replace("lemma pools","lemma pools (u : Setup)").replace("M.Light P","M.Light u P").replace("M.Pools P","M.Pools u P")
 .replace("M.double_light h","M.double_light u h"))
s+=a+lines('Allocation',102,103)
s="module\npublic import New617.Sparse\n@[expose] public section\n"+lines("Allocation",8,14)+s+"\nend CaseA.Model\nend\n"
emit("Pool",s)
s=read("CaseAFill").replace("public import Cutoff298.CaseAArrive","public import New617.Sparse")
s=(s.replace("theorem fill","theorem fill (u : Setup)").replace("1/2980000","eps")
    .replace("≤ a)","≤ u.a)").replace("0.016849","u.w").replace("0.219812","u.V")
    .replace("1-z-pad","1-z-u.p").replace("z+pad","z+u.p")
    .replace("(1-M.mass T)/(1-u.w-pad)","(1-M.mass T)*u.P")
    .replace("    norm_num [pad]\n    linarith only [nn]","    linarith only [mul_le_mul_of_nonneg_left u.pmin nn]")
    .replace("M.sparse floor tiny clq light tu (by norm_num) early","M.fillBound u nn (M.sparse u floor tiny clq light tu u.p0 (by linarith only [u.p1,u.p2,u.vp]) u.A0 early)")
    .replace("M.sparse floor tiny clq light\n","M.fillBound u nn (M.sparse u floor tiny clq light\n")
    .replace("(show (u.w:ℝ) ≤ u.V by norm_num)","u.p0 (by linarith only [u.p1,u.p2,u.vp]) u.A0")
    .replace("(max_le le_rfl bad)))","(max_le le_rfl bad))))")
    .replace("linarith [early y t]","linarith only [u.vp,early y t]")
    .replace("left y hy (by linarith)","left y hy (bad.trans u.vp.le)")
    .replace("M.sparse floor tiny","M.sparse u floor tiny")
    .replace("rz⟩) z1 (by","rz⟩) (u.p0.trans u.p1) (by linarith only [u.p2,z1]) (by\n      linarith only [u.A1,mul_le_mul_of_nonneg_left z1 (show 0 ≤ 2*u.p-2*eps by linarith only [u.p0,u.p1])]) (by")
    .replace("by unfold pad;linarith","by linarith only [u.p2,z0,z1,u.wp,u.p0,u.p1,M.pos,tiny]"))
s=s.replace("have up := M.fillBound u nn (M.sparse u floor tiny", "have up := M.sparse u floor tiny").replace("have up := M.sparse u floor tiny","have up := M.sparse u floor tiny (z:=z)")
emit("Fill",s)

# The new State uses the disjoint union convention and credit accounting
# from the old State. Specialize these interfaces to the new fields.
s=extract("Move",["Move"],[(13,13),(104,121)])
s=s.replace("lemma row_cross","lemma row_cross {U : ℝ}").replace("0.017536","U")
s=s.replace("0.00759 + (0.019892-(M.phi Y-J.card))/2","U-(M.phi Y-J.card)/2")
emit("Cross",s)
header="""module
public import New617.Base
public import Cutoff298.Cross
@[expose] public section
open Finset Davis617 Erdos617.ColoredLists
open scoped Classical
noncomputable section
namespace CaseA.Model.Frame.State
variable {V : Type*} [Fintype V] {M : Model V} {r : ℕ} {u : Setup}
    {F : M.Frame u r} (s : F.State)
"""
s=lines("State",68,69)+lines("State",78,79)+lines("State",87,131)
for old,new in [('s.plan.fixed.sep','F.sep'),('s.outY','F.out _'),('s.plan.partition','F.cover'),
                ('s.B','F.B'),('s.C','F.C'),('s.L','F.L'),('s.Y','F.Y'),
                ('0.078322','u.lam'),('0.038836','u.ξ'),('0.288506','u.σ+u.γ'),('0.065044','u.γ'),
                ('s.F','s.total'),('def F ','def total '),('unfold F U','unfold total U'),
                ('at * <;> linarith','at * <;> linarith only [h,u.θp,u.θl,u.sp,show 0 < eps by norm_num [eps]]')]:
    s=s.replace(old,new)
emit("Credits",header+s+"\nend CaseA.Model.Frame.State\nend\n")

# Reuse the global sum over arrivals. The new local cost proof pays a
# missing pair with fractions, and is passed as the "closed" argument.
s=extract("Charge",["Charge"],[(108,117),(121,126),(128,145)])
s=s.replace("theorem finish","variable {V ι : Type*} [Fintype V] (M : Model V)\ntheorem finishSum")
s=s.split("    (closed :")[0]+'''    (closed : let F (x) := ∑ i ∈ U, if x ∈ arrivals i then price i x else 0
              ∀ i ∈ U, M.W (rows i) / 2 ≤ M.ρ * ∑ x ∈ rows i, F x) : False := by
  let F (x) := ∑ i ∈ U, if x ∈ arrivals i then price i x else 0
  have up := sum_le_sum closed
'''+lines("Charge",128,145).split("\nend")[0]+"\nend CaseA.Model\nend\n"
emit("FinishSum",s.replace("    (non :", "    (_non :"))

emit("Residual",read("Residual"))
s=lines("Unary",21,28).replace("s.L","F.L").replace("s.F","s.total").replace("0.039485","u.θ").replace("by norm_num : (0 : ℝ) ≤ u.θ","u.θp.le")
s+="\nvariable {i : V} {R L : Finset V}\n"
b=lines("Blocking",53,100)
b=b.replace("s.C","F.C").replace("s.B","F.B").replace("0.078322","u.lam").replace("s.tiny","F.hρ")
b=b.replace("by linarith [F.hρ]","by linarith only [u.θp,u.θl,u.xi,F.hρ]")
b=b.replace("linarith only [t,v,eq,F.hρ]","linear_combination t + v + F.hρ + u.θl + eq")
b=b.replace("p.v","v").replace("lemma block_many","lemma block_many {v : ℝ}")
b=b.replace("def active (_s : M.State r)","def special (_s : F.State)").replace("active","special")
b=b.replace("have u : M.seen","have inc : M.seen").replace("M.mass_mono u","M.mass_mono inc")
s+=b
emit("Block",header.replace("New617.Base","Cutoff298.Credits\npublic import Cutoff298.Residual")+s+"\nend CaseA.Model.Frame.State\nend")

# Only the bijection from increasing pairs to unordered edges is needed.
s=read("Tao101a").replace("public import Cutoff298.Matrix","public import Cutoff298.Erdos617")
emit("EdgeMap",s.split("/-- Equality of the color sets")[0]+"\nend\nend Tao101a\n")

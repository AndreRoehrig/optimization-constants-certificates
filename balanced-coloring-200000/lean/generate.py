"""Generate explicit rational witnesses for Lean. Lean checks every field."""
from fractions import Fraction as F
from pathlib import Path
import re

S = 10**12
e, L = F(1,200000), F("6.1")
def up(t):
    return F(-((-t*S)//1),S)
def literal(y):
    if isinstance(y,str):
        return y
    assert (y*S).denominator == 1 and y >= 0
    n=int(y*S)
    return f"{n//S}.{n%S:012d}".rstrip("0").rstrip(".")

def row(n,A,a,m,w,s,V,lam,q,x):
    K=up(n+1/m)
    p0=F(".56")*a+e
    p=F("1.1")*a+e
    P=up(1/(1-w-p0))
    eta=up((P-1)*A)
    g=up(a*a+e)
    xi=up(q/2+a*(P-1)+e)
    theta=lam-xi-e
    def prof(j):
        v=j*lam
        b=up(1/(V-v))
        if j==0:
            h=up(max((z+p)/(z*(1-z-p)) for z in (w,V)))
            disc=0
        else:
            h=up(1/((1-p-V)*(1-v-p)))
            disc=up(A*(v+p)/(1-v-p))
        c=up(max(h,b)*(1 if j else L))
        M=up(max(a*h,m*b))
        Q=up(max(b,b+(h-b)*A))
        T=up(n+j+max(c,1/m))
        code='⟨'+', '.join(map(literal,[v,b,h,c,M,disc,Q,T]))+'⟩'
        return code,Q+b*x,T+c*x,Q,T
    base,Q,T,Q0,T0=prof(0)
    U=up(max((eta+a*L*Q0)**2+e*T0**2,
             max(x,a*L*Q)**2+e*T**2)/2)
    beta=up(4*U/(L-2))
    pl=up(U/(1-e))
    mi=pl+eta
    gamma=up(max(pl+e,(U+eta)/(2*s-e)-eta+2*e))
    G=up((beta+max(eta+a,x)**2+e*(K+2)**2)/2)
    single,q1,t1,_,_=prof(1)
    two,q2,t2,_,_=prof(2)
    W=up(G+g*q1)
    C1=up(U+(max(x,eta+a*(q1+1))**2+e*t1**2)/2)
    C2=up(U+(max(x,eta+a*(q2+2))**2+e*t2**2)/2)
    return [n,A,a,m,w,s,V,lam,q,x,K,p,p0,P,eta,g,xi,theta,gamma,U,beta,pl,mi,G,W,base,single,two,C1,C2]

def make():
    dst=Path('New617')
    fields=re.findall(r'^  (\w+\x27*) :', (dst/'Config.lean').read_text().split('structure Setup where')[1],re.M)
    A=F(1)
    prev=-1
    for i,line in enumerate(Path('../cases.txt').read_text().splitlines()[1:],1):
        n,*z=map(F,line.split())
        data=row(n,A,*z)
        text="""module
public import New617.Config
@[expose] public section
noncomputable section
namespace CaseA
set_option maxHeartbeats 12000000 in
def table%d : Setup where
"""%i
        for field,y in zip(fields,data):
            text+=f"  {field} := {literal(y)}\n"
        for field in fields[len(data):]:
            if field in ['fg','fs','ft']:
                code='by\n    constructor <;> norm_num [eps]'
            elif field in ['bx',"bx'",'b1',"b1'",'uneg','upos',"upos'",'gs1','s0','s1','t0','t1']:
                code='by norm_num [eps,Scale.Q,Scale.T]'
            elif field in ['h0','h1','h2','h3','l0','l1']:
                code='by norm_num [OneTest]'
            else:
                code='by norm_num [eps]'
            text+=f"  {field} := {code}\n"
        text+="end CaseA\n"
        f=dst/f'Table{i}.lean'
        if not f.exists() or f.read_text()!=text:
            f.write_text(text)
        A-=z[0]*(n-prev)
        prev=n
if __name__=='__main__':
    make()

def selector():
    text="module\npublic import New617.Rank\n"
    text+="".join("public import New617.Table%d\n"%i for i in range(1,19))
    text+="""
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 4500000 in
theorem seed_exists {V : Type*} (P : Finset V) (d : V → ℝ)
    (sz : 200000 ≤ P.card) (nn : ∀ i ∈ P, 0 ≤ d i) (low : ∑ i ∈ P, d i < 1) :
    ∃ c T, Seed c P T d := by
  by_contra! no
  have step := fun c n b => @next_rank V P d sz nn no c n b
  have h0 : Spent P d 0 1 := ⟨∅,empty_subset _,rfl,by simpa using low⟩
"""
    prev=-1
    A=F(1)
    for i,line in enumerate(Path('../cases.txt').read_text().splitlines()[1:],1):
        n,a,*_=map(F,line.split())
        nb=A-(n-prev)*a
        cons=literal(abs(nb))
        if nb<0:cons='(-'+cons+')'
        text+=f"""  have h{i} : Spent P d {int(n)+1} {cons} := by
    have t := step table{i} _ _ h{i-1} (by decide) (by change {literal(A)} ≤ ({literal(A)} : ℝ);exact le_rfl)
    change Spent P d {int(n)+1} ({literal(A)} - ((({int(n)}:ℕ):ℝ)+1-({prev+1}:ℕ))*{literal(a)}) at t
    norm_num at t ⊢
    exact t
"""
        A=nb;prev=int(n)
    text+="""  obtain ⟨S,_,_,h⟩ := h18
  have q : 0 ≤ ∑ i ∈ P \\ S, d i := sum_nonneg fun _ h => nn _ (mem_sdiff.mp h).1
  linarith only [h,q]
end CaseA
"""
    Path('New617/Selector.lean').write_text(text)
if __name__=='__main__':
    selector()

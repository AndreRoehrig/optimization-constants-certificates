module

public import Cutoff298.CaseABlocking
@[expose] public section
open Finset
noncomputable section
namespace CaseA

/-- Upper bound for the mass of a single vertex. -/
abbrev eps : ℝ := 1/200000

/-- A scalar endpoint test in the single prescribed vertex estimate. -/
def OneTest (C W M θ D E f z : ℝ) : Prop :=
  0 < D ∧ 0 < E ∧ 0 < f ∧
  C/E + M*(z-θ) < D ∧ (C-W)/E + W/f + M*(z-θ) < D

/-- Linear majorants for the column loads and their sums. -/
structure Scale where
  v : ℝ
  b : ℝ
  h : ℝ
  c : ℝ
  M : ℝ
  D : ℝ
  q : ℝ
  t : ℝ

def Scale.Q (s : Scale) (d : ℝ) := s.q+s.b*d
def Scale.T (s : Scale) (d : ℝ) := s.t+s.c*d
def Scale.load (s : Scale) (a m : ℝ) := max (s.h*a) (s.b*m)
structure Fits (s : Scale) (a m w V p A n j L : ℝ) : Prop where
  vp : 0 ≤ s.v
  vV : s.v < V
  bp : 0 < s.b
  hp : 0 < s.h
  cp : 0 < s.c
  mp : 0 < s.M
  dp : 0 ≤ s.D
  qp : 0 ≤ s.q
  tp : 0 ≤ s.t
  large : 1 ≤ s.b*(V-s.v)
  small : (s.v = 0 ∧ s.D=0 ∧
      w+p ≤ s.h*w*(1-w-p) ∧ V+p ≤ s.h*V*(1-V-p)) ∨
    (s.v+p < 1 ∧ 1 ≤ s.h*(1-p-V)*(1-p-s.v) ∧ A*(s.v+p) ≤ s.D*(1-s.v-p))
  glob : s.h*a ≤ s.M
  loc : s.b*m ≤ s.M
  cap : L*s.M ≤ 1
  sh : L*s.h ≤ s.c
  sb : L*s.b ≤ s.c
  cq : s.b ≤ s.q
  cq' : s.b+(s.h-s.b)*A ≤ s.q
  ct : n+j+s.c ≤ s.t
  ct' : n+j+1/m ≤ s.t

/-- A full case of the finite certificate. Constants after x are witnesses
for inequalities, and need not be exact extrema. -/
structure Setup where
  N : ℕ
  A : ℝ
  a : ℝ
  m : ℝ
  w : ℝ
  σ : ℝ
  V : ℝ
  lam : ℝ
  q : ℝ
  x : ℝ
  K : ℝ
  p : ℝ
  pad : ℝ
  P : ℝ
  η : ℝ
  g : ℝ
  ξ : ℝ
  θ : ℝ
  γ : ℝ
  U : ℝ
  β : ℝ
  plus : ℝ
  minus : ℝ
  G : ℝ
  W : ℝ
  base : Scale
  single : Scale
  two : Scale
  C1 : ℝ
  C2 : ℝ
  npos : 1 ≤ N
  ncap : N ≤ 200000
  AP : 0 < A
  ap : 0 < a
  mp : 0 < m
  wp : 0 < w
  sp : 0 < σ
  shalf : σ < 0.5
  vp : w < V
  lp : 0 < lam
  qp : 0 < q
  xp : 0 < x
  xp' : x ≤ 0.043
  kp : 0 < K
  kcap : (N:ℝ)+1/m ≤ K
  p0 : eps ≤ pad
  p1 : pad ≤ p
  p2 : V+p < 1
  A0 : a < (2*pad-2*eps)*(1-w-pad)
  A1 : a < (2*p-2*eps)*(1-V-p)
  pmin : 1 ≤ P
  plim : 1 ≤ P*(1-w-pad)
  eta : (P-1)*A ≤ η
  ep : 0 < η
  gl : a*a+eps ≤ g
  gs : g < w^2
  gp : 0 < g
  qsmall : q+2*eps < 1
  qfull : a < q*(lam+a-eps-q/2)
  cred : q/2+a*(P-1)+eps ≤ ξ
  xi : 0 < ξ
  θp : 0 < θ
  θl : θ ≤ lam-ξ-eps
  θs : lam-ξ < σ
  gu : plus+eps/2 < γ
  gp' : 0 < γ
  gain : U+η < (2*(γ+η)-eps)*(σ-eps/2)
  lowPt : w+a*P < σ
  hiPt : σ < V+a*P
  mu : 0 < U
  err : 2*U ≤ 0.068
  bet : 4*U ≤ (6.1-2)*β
  pp : 0 < plus
  pp' : U ≤ plus*(1-eps)
  pm : plus+η ≤ minus
  pm' : minus < 1
  fg : Fits base a m w V p A N 0 6.1
  v0 : base.v = 0
  d0 : base.D = 0
  fs : Fits single a m w V p A N 1 1
  v1 : single.v = lam
  ft : Fits two a m w V p A N 2 1
  v2 : two.v = 2*lam
  bx : 2*(x^2+eps*base.T x^2) < (6.1-2)*(2*x-x^2-eps*K*(K+1))
  bx' : 2*((a*6.1*base.Q x)^2+eps*base.T x^2) < (6.1-2)*(2*x-x^2-eps*K*(K+1))
  b1 : 2*(1+eps*base.T 1^2) < (6.1-2)*(1-eps*K*(K+1))
  b1' : 2*((a*6.1*base.Q 1)^2+eps*base.T 1^2) < (6.1-2)*(1-eps*K*(K+1))
  uneg : (η+a*6.1*base.Q 0)^2+eps*base.T 0^2 ≤ 2*U
  upos : x^2+eps*base.T x^2 ≤ 2*U
  upos' : (a*6.1*base.Q x)^2+eps*base.T x^2 ≤ 2*U
  g0 : β+(η+a)^2+eps*(K+2)^2 ≤ 2*G
  g1 : β+x^2+eps*(K+2)^2 ≤ 2*G
  gs1 : G+g*single.Q x ≤ W
  Wp : 0 ≤ W
  Wle : W ≤ C1
  s0 : 2*U+x^2+eps*single.T x^2 ≤ 2*C1
  s1 : 2*U+(η+a*(single.Q x+1))^2+eps*single.T x^2 ≤ 2*C1
  t0 : 2*U+x^2+eps*two.T x^2 ≤ 2*C2
  t1 : 2*U+(η+a*(two.Q x+2))^2+eps*two.T x^2 ≤ 2*C2
  range0 : σ ≤ (1-minus-γ)/2
  range1 : (1-minus-γ)/2 ≤ 1-a-ξ-w
  range2 : 1-a-ξ-w ≤ 1+plus
  h0 : OneTest C1 W single.M θ (σ-single.D) (1-minus-γ-σ) (1-a-ξ-σ) σ
  h1 : OneTest C1 W single.M θ ((1-minus-γ)/2-single.D) ((1-minus-γ)/2)
    (1-a-ξ-(1-minus-γ)/2) ((1-minus-γ)/2)
  h2 : OneTest C1 W single.M θ (1-a-ξ-w-single.D) (1-a-ξ-w) w (1-a-ξ-w)
  h3 : OneTest C1 W single.M θ (1+plus-single.D) (1+plus) w (1+plus)
  l0 : OneTest C1 W single.M θ (1-minus-γ-σ-single.D) (1-minus-γ-σ) (σ-a*P) σ
  l1 : OneTest C1 W single.M θ (1-minus-γ-(V+a*P)-single.D) (1-minus-γ-(V+a*P)) V (V+a*P)
  tpos : 0 < 1-2*(σ+γ)-minus-two.D
  tlist : 1-2*(σ+γ) ≤ 1-a-σ-ξ-lam
  tfinal : C2/(1-2*(σ+γ))+two.M*(σ-θ) +
    (1-2*(σ+γ)-minus-two.D)*g/(1-a-σ-ξ-lam)^2 < 1-2*(σ+γ)-minus-two.D
end CaseA

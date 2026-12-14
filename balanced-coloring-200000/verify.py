"""Exact numerical certificate for the 200,000 cutoff. Standard library only."""
from fractions import Fraction as F
from pathlib import Path
import sys

R = 200_000
e = F(1, R)
L, B, t = F("6.1"), F("4.5"), F(".93")
eps, s0, xmax = F(".068"), F(".738"), F(".043")
checks = 0


def require(ok, name):
    global checks
    if not ok:
        raise ArithmeticError(name)
    checks += 1


def partition():
    require(L >= B >= 2 and B >= L/2, "penalties")
    require(eps + t < 1 and t*L/2 >= 2, "small part")
    require((1-s0)**2 >= eps and s0 < 1, "large part")
    require(L*s0 >= B and B*s0 >= 2, "neighborhood")
    require(B*t-2-e >= 2+4*xmax+e, "reinsertion")


def case(N, Delta, a, m, w, sigma, V, lam, q, x):
    require(0 < Delta <= 1 and 0 < x <= xmax, "size")
    K, g = N+1/m, a*a+e
    require(0 < a < w < V < 1 and w*w > g and 0 < m < 1, "seed")
    require(K < R and 0 < 2*lam < V, "range")
    p0, p = F(".56")*a+e, F("1.1")*a+e
    for z, y in [(w, p0), (V, p)]:
        require(0 < y < 1-z and (2*y-2*e)*(1-z-y) > a, "subset")
    P = 1/(1-w-p0)
    eta = (P-1)*Delta
    xi = q/2 + a*(P-1)+e
    theta = lam-xi-e
    require(0 < q < 1-2*e and q*(lam+a-e-q/2) > a, "light arrivals")
    require(0 < theta < sigma < F(1, 2) and sigma >= lam-xi, "contacts")
    require(w+a*P < sigma < V+a*P, "light one-point range")

    def flow(j):
        v = j*lam
        b = 1/(V-v)
        if not j:
            h = max((z+p)/(z*(1-z-p)) for z in (w, V))
            loss = 0
        else:
            h = 1/((1-p-V)*(1-p-v))
            loss = Delta*(v+p)/(1-v-p)
        return b, h, max(h, b), max(h*a, b*m), loss

    def Q(j, u):
        b, h, *_ = flow(j)
        return b*(1+u) + max(0,h-b)*Delta

    def T(j, u):
        weight = L if j == 0 else 1
        c = weight*flow(j)[2]
        return N + j + max(1/m,c) + c*u

    require(L*flow(0)[3] <= 1, "base capacity")
    for j in (1, 2):
        require(flow(j)[3] <= 1, "extension capacity")

    def plus(u):
        return max(u, a*L*Q(0,u))**2 + e*T(0,u)**2

    for u in (x, 1):
        require(2*u-u*u-e*K*(K+1) > 2*plus(u)/(L-2), "positive excess")
    delta = max((eta+a*L*Q(0,0))**2 + e*T(0,0)**2, plus(x))
    require(delta <= eps, "partition error")
    U, beta = delta/2, 2*delta/(L-2)
    pos = U/(1-e)
    neg = pos+eta
    require(neg < 1, "nonempty parts")
    gamma = max(pos+e, (U+eta)/(2*sigma-e)-eta+2*e)
    require(gamma > pos and 2*(gamma-pos)>e, "heavy threshold")
    require((2*(gamma+eta)-e)*(sigma-e/2) > U+eta, "heavy arrivals")
    G = (beta + max(eta+a,x)**2 + e*(K+2)**2)/2

    def joint(j):
        return U + (max(x,eta+a*(Q(j,x)+j))**2+e*T(j,x)**2)/2

    C1, C2 = joint(1), joint(2)
    W = G+g*Q(1,x)
    require(W <= C1, "convex endpoints")
    M1, loss1 = flow(1)[3:]
    M2, loss2 = flow(2)[3:]
    b, c = 1-neg-gamma, 1-a-xi
    require(sigma <= b/2 <= c-w <= 1+pos and V+a*P < b, "switches")

    def single(z, light):
        if light:
            E, D, f = b-z, b-z-loss1, z-a*P
        else:
            E, D, f = max(z,b-z), z-loss1, max(w,c-z)
        require(min(E,D,f)>0 and E>=D, "single lists")
        cost = C1/E + W*max(0,1/f-1/E) + M1*(z-theta)
        require(cost < D, "single conflict")
        return cost/D

    single_ratio = max([single(z, False) for z in (sigma,b/2,c-w,1+pos)]
                       + [single(z, True) for z in (sigma,V+a*P)])
    E = 1-2*(sigma+gamma)
    D = E-neg-loss2
    f = 1-a-sigma-xi-lam
    require(min(D,E,f)>0 and E>=D, "pair lists")
    pair_ratio = (C2/min(E,f) + M2*(sigma-theta))/D + g/f**2
    require(pair_ratio < 1, "pair conflict")
    return delta, single_ratio, pair_ratio


def main():
    partition()
    data = Path(__file__).with_name("cases.txt").read_text(encoding="ascii").splitlines()
    require(data[0].split() == "N a m w sigma V lambda q x".split(), "header")
    prev, remaining, rows = -1, F(1), []
    for line in data[1:]:
        n, *values = line.split()
        n, params = int(n), list(map(F,values))
        require(n>prev and n>0 and len(params)==8, "case order")
        result = case(n, remaining, *params)
        rows.append(result)
        if "--verbose" in sys.argv:
            print("N", n, "upper bounds in millionths", *(ceil_scaled(x) for x in result))
        remaining -= (n-prev)*params[0]
        prev = n
    require(remaining <= 0, "coverage")
    print("Verified", len(rows), "cases and", checks, "exact rational checks for r >=", R)
    print("Rank coverage", 1-remaining)
    for name, vals in zip(("partition error", "one point", "two points"), zip(*rows)):
        print(name, "<=", ceil_scaled(max(vals)), "/ 1000000")


def ceil_scaled(value):
    return -((-value.numerator * 10**6)//value.denominator)


if __name__ == "__main__":
    main()

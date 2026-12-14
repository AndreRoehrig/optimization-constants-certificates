"""Separate interval replay. Subdivide d and z instead of using convexity.
No import from the endpoint verifier. Input consists solely of cases.txt.
"""
from fractions import Fraction as Rat
from pathlib import Path

unit = Rat(5, 10**6)
scale = Rat(61, 10)
zero = Rat(0)
bins = {"excess": 0, "heavy": 0, "light": 0}


def certify(label, lo, hi, predicate, depth=0):
    if predicate(lo, hi):
        bins[label] += 1
        return
    if depth >= 40:
        raise ArithmeticError((label, lo, hi))
    mid = (lo + hi)/2
    certify(label, lo, mid, predicate, depth+1)
    certify(label, mid, hi, predicate, depth+1)


def ensure(condition):
    if not condition:
        raise ArithmeticError("A rational inequality failed")


def replay(parameters, left):
    n, a, m, w, sigma, V, lam, q, dmax = parameters
    kmax = n + 1/m
    slack = Rat(14, 25)*a + unit
    p = Rat(11, 10)*a + unit
    increase = (slack+w)/(1-slack-w)
    eta = left*increase
    xi = q/2 + increase*a + unit
    deduction = lam-unit-xi
    ensure(0 < 2*lam < V and 0 < dmax < Rat(43,1000))
    ensure(0 < deduction and lam-xi <= sigma and w+a*(1+increase)<sigma)
    ensure(w*w > a*a+unit and (lam+a-unit-q/2)*q > a)
    ensure((2*slack-2*unit)*(1-w-slack)>a and (2*p-2*unit)*(1-V-p)>a)
    ensure(0 < w < V < 1-p and 0 < q < 1-2*unit)

    # Return a bound on the two squares from the random-subset inequality.
    # Evaluate the row-count expression separately with no additions and with
    # the largest possible number of additions, using the internal doubles.
    def loads(j, d):
        blocked = j*lam
        if j == 0:
            ratio = max((1/(1-z-p)-1)/z for z in [w, V])
            lost = zero
            mul = scale
        else:
            ratio = (1/(1-V-p)-1/(1-blocked-p))/(V-blocked)
            lost = left*(1/(1-blocked-p)-1)
            mul = 1
        cap = max(m/(V-blocked), a*ratio)
        ensure(cap*mul < 1)
        peak = max(ratio, 1/(V-blocked))
        count = max(n+j+h+mul*peak*(1+d-m*h) for h in [zero, 1/m])
        # Split the bound on total load according to whether a given light
        # deficit or the remaining doubles give the larger term.
        total = max(ratio*A+(1+d-A)/(V-blocked) for A in (zero, left))
        return count, a*(j+mul*total), total, cap, lost

    def excess_ok(low, high):
        count, deficit = loads(0, high)[:2]
        required = (2*low-high**2-unit*kmax*(kmax+1))*(scale/2-1)
        return required > max(deficit,high)**2 + count**2*unit

    certify("excess", dmax, Rat(1), excess_ok)
    neg_count, neg_sum = loads(0, zero)[:2]
    pos_count, pos_sum = loads(0, dmax)[:2]
    loss = max((eta+neg_sum)**2+unit*neg_count**2,
               max(pos_sum,dmax)**2+unit*pos_count**2)
    ensure(loss <= Rat(67651, 10**6))
    mu = loss/2
    upper = mu/(1-unit)
    lower = eta + upper
    gamma = max(upper+unit, (mu+eta)/(2*sigma-unit)-eta+2*unit)
    ensure(2*(gamma-upper)>unit and 2*sigma<1)
    ensure((gamma+eta-unit/2)*(2*sigma-unit)>mu+eta)
    contact = loss/(scale-2)+(max(eta+a,dmax)**2+unit*(kmax+2)**2)/2
    edge = a*a+unit

    def cost_data(j):
        k, mass, total, cap, lost = loads(j, dmax)
        cost = mu+(max(dmax,eta+mass)**2 + k*k*unit)/2
        return cost, contact+total*edge, cap, lost

    full, special, cap, discarded = cost_data(1)
    ensure(full >= special)
    other = 1-lower-gamma

    def one_point(low, high, heavy):
        if heavy:
            den = low-discarded
            partner = max(low, other-high)
            support = max(1-a-xi-high, w)
        else:
            partner = other-high
            den = partner-discarded
            support = low-a*(1+increase)
        if min(den, partner, support) <= 0:
            return False
        priced = (full-special)/partner + special/min(support,partner)
        return priced+cap*(high-deduction) < den

    certify("heavy", sigma, 1+upper, lambda lo, hi: one_point(lo,hi,True))
    certify("light", sigma, V+a*(1+increase), lambda lo, hi: one_point(lo,hi,False))

    pair, _, cap, discarded = cost_data(2)
    partner = 1-2*sigma-2*gamma
    den = partner-lower-discarded
    support = 1-a-sigma-lam-xi
    ensure(min(den, partner, support)>0)
    # Clear all denominators in the last probability test.
    ensure(pair*support**2 < min(partner,support) *
           (den*(support**2-edge) - cap*(sigma-deduction)*support**2))


def main():
    lines = Path(__file__).with_name("cases.txt").read_text(encoding="ascii").splitlines()
    ranks = []
    for line in lines[1:]:
        args = [Rat(s) for s in line.split()]
        n = int(args[0])
        ensure(n == args[0] and len(ranks)<=n and sum(ranks)<1)
        replay(args, 1-sum(ranks))
        ranks.extend([args[1]]*(n+1-len(ranks)))
    ensure(sum(ranks)>1)
    print("Independent rational interval audit passed for", len(lines)-1, "cases")
    print("Verified intervals", bins)


if __name__ == "__main__":
    main()

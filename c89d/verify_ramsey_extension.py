"""Check a proposed extension of the published g_{5,7} flag certificate to C89d.

The input is certificates/g_57.json from New Ramsey Multiplicity Bounds
by Olaf Parczyk, Sebastian Pokutta, Christoph Spiegel and Tibor Szabó,
https://zenodo.org/records/6602512 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
The local copy preserves the original JSON bytes with gzip compression.
The checker also accepts the uncompressed JSON or the original certificates.zip.
The paper and its flag normalization are at https://arxiv.org/pdf/2206.04036
(Proposition 4.2, equation (11), and Section 4.3).

Write R_j and B_j for red and blue clique densities. Interpret an edge of
the PPSS graph as blue. Their g_{5,7} certificate proves R_5 >= L on
blue-K7-free graphons. On each admissible eight-vertex host the density
of the independent five-set minus the flag expression is at least L.
Keep the same positive semidefinite forms on arbitrary graphs by giving
any missing flag a zero row and column. On the eight other host classes
the independent-five-set density is zero. This checker verifies that
99 times the blue K7 density minus the flag expression is >= L on each.
By the same flag averaging, every graphon then satisfies R_5+99 B_7 >= L.
The published inequalities on the original 12,338 hosts are inputs.

For the deduction using published inputs, sample an ordered
edge xy and its colour. Let d be the mass of vertices joined to both x
and y in this colour, with weight w(z)=W_colour(x,z)*W_colour(y,z).
For d>0 apply the new inequality in the space with measure w(z)dz/d,
using the edge colour for the five-clique. Multiply by d**7. The first
term is d**2 times the unnormalised mass of five-cliques completing xy
to a seven-clique. The second is bounded by 99 times the global
opposite-colour seven-clique density since w<=1. The inequality after
multiplication also holds for d=0. Average over xy and its colour:
the first term is at most C=R_7+B_7 and the second at most 99*C.
Goodman's inequality E[d]=R_3+B_3>=1/4 and Jensen give
100*C >= L*E[d**7] >= L/4**7. Goodman's inequality follows from
R_3+B_3=1-3*E[p(x)*(1-p(x))] for red degree p(x).

For the optional stronger deduction use the neighbourhood dichotomy
proved in README.md. The (5,7) split uses R_5+99 B_7>=L.
The (6,6) split uses Pinho's November 2026 bound for R_6+B_6. One
application gives a (6,7) pair, and colour symmetry supplies (7,6).
One final equal split gives the (7,7) claim.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from hashlib import sha256
from itertools import combinations, permutations
import gzip
import json
from math import comb
from pathlib import Path
import sys
from zipfile import ZipFile

ARCHIVE_HASH = "5d7b64c668e4be26bfeb54d7ce4899466435c3e748a5c8384a400a049b62b7ba"


def load_certificate(path):
    if path.suffix == ".zip":
        with ZipFile(path) as archive:
            content = archive.read("certificates/g_57.json")
    elif path.suffix == ".gz":
        with gzip.open(path, "rb") as compressed:
            content = compressed.read()
    else:
        content = path.read_bytes()
    assert sha256(content).hexdigest() == ARCHIVE_HASH
    return json.loads(content)


@cache
def edges(word):
    # The seven ordinary vertices form a clique. Only the apex ('a')
    # and its non-neighbours ('x') fail to form an edge.
    return "".join(
        f"{i+1}{j+1}" for i, j in combinations(range(len(word)), 2)
        if {word[i], word[j]} != {"a", "x"}
    )


@cache
def flag_name(roots, unlabelled):
    canonical = min(edges(roots + rest) for rest in permutations(unlabelled))
    suffix = f"({len(roots)})" if roots else ""
    return f"{len(roots)+len(unlabelled)}:{canonical}{suffix}"


def check_extended_certificate(data):
    assert data["order_of_admissible_graphs"] == 8
    assert data["number_of_admissible_graphs"] == 12338
    assert len(set(data["admissible_graphs"])) == 12338
    types = {name: i for i, name in enumerate(data["types"])}
    flags = [{name: i for i, name in enumerate(group)} for group in data["flags"]]
    certified = Fraction(data["bound"])
    assert certified > Fraction(1978, 10**7)

    @cache
    def gram_row(t, i):
        return tuple(map(Fraction, data["r_matrices"][t][i]))

    @cache
    def diagonal(t):
        rows = data["qdash_matrices"][t]
        assert all(not any(row[1:]) for row in rows)
        weights = tuple(Fraction(row[0]) for row in rows)
        assert all(w >= 0 for w in weights)
        return weights

    @cache
    def gram_entry(t, i, j):
        left, right = gram_row(t, i), gram_row(t, j)
        return sum(a*b*w for a, b, w in zip(left, right, diagonal(t), strict=True))

    for degree in range(8):
        # A host containing a K7 is specified by the degree of vertex eight.
        # An ordering of the apex, its neighbours and its non-neighbours
        # occurs degree! * (7-degree)! times in the 8! labelled orderings.
        counts = Counter()
        k7_hits = 0
        orderings = 8 * comb(7, degree)
        for apex in range(8):
            other = [i for i in range(8) if i != apex]
            for neighbours in combinations(other, degree):
                word = tuple("a" if i == apex else "n" if i in neighbours else "x"
                             for i in range(8))
                if len(edges(word[:7])) == 42:
                    k7_hits += 1
                for k in (0, 2, 4, 6):
                    roots = word[:k]
                    t = types.get(f"{k}:{edges(roots)}")
                    if t is None:
                        continue  # This labelling does not match a listed type.
                    mid = (8+k) // 2
                    first = flags[t].get(flag_name(roots, tuple(sorted(word[k:mid]))))
                    second = flags[t].get(flag_name(roots, tuple(sorted(word[mid:]))))
                    if first is not None and second is not None:
                        counts[t, min(first, second), max(first, second)] += 1
        k7 = Fraction(k7_hits, orderings)
        assert k7 == Fraction((1, 1, 1, 1, 1, 1, 2, 8)[degree], 8)
        total = sum((count * gram_entry(*key) for key, count in counts.items()), Fraction())
        flag_score = total / orderings
        penalty_needed = (certified + flag_score) / k7
        assert penalty_needed < 99, (degree, penalty_needed)
        print(f"Apex degree {degree}: penalty needed {float(penalty_needed):.8f} < 99")
    return Fraction(1978, 10**7)  # Round downward from the archived rational.


def extend(k, l, red_child, blue_child, p, s):
    a, b = red_child
    c, d = blue_child
    return (min(s * p**(k-1) * a, (1-p)**k * c),
            min(p**l * b, (1-s) * (1-p)**(l-1) * d))


def bounds_from_extension(lower):
    half = Fraction(1, 2)
    published = lower / (100 * 4**7)
    c6 = Fraction(8280981029, 250000000000000)
    p, s = Fraction(607, 1000), Fraction(88, 1000)
    a5 = Fraction(8026, 10**9)
    pair57 = (a5, (lower-a5)/99)
    red6 = c6 * (1-s) / (2-s)
    pair66 = (red6, c6-red6)
    pair67 = extend(6, 7, pair57, pair66, p, s)
    red, blue = extend(7, 7, pair67, pair67[::-1], half, half)
    assert red == blue
    assert published == Fraction(989, 8192000000000)
    assert red == Fraction(320099535580902610483249, 704000000000000000000000000000000)
    incumbent = Fraction(1, comb(491, 6))
    for label, result in (("Published inputs", published), ("With the November K6 input", red)):
        print(f"{label}: C89d >= {result} ({float(result):.12g}), "
              f"{float(result/incumbent):.2f} times the listed lower bound.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are active.")
    default = Path(__file__).with_name("ppss_g57.json.gz")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    bounds_from_extension(check_extended_certificate(load_certificate(path)))

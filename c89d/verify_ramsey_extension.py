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

The two-colour neighbourhood argument and the two sets of inputs for C89d
are given in README.md. rooted_bounds.py checks all subsequent arithmetic.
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

from rooted_bounds import rooted_bounds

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


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all exact checks are active.")
    default = Path(__file__).with_name("ppss_g57.json.gz")
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else default
    lower = check_extended_certificate(load_certificate(path))
    rooted_bounds(lower/99, Fraction(18577, 10**14), Fraction(16877, 10**13))

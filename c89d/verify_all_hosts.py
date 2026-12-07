"""Construct integer flag squares and check every eight-vertex host."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from rooted_bounds import rooted_bounds
from verify_ramsey_extension import load_certificate

HERE = Path(__file__).resolve().parent


def unpack(label):
    size, text = label.split(":")
    word = text.split("(")[0]
    assert len(word) % 2 == 0
    mask = 0
    for a, b in zip(word[::2], word[1::2]):
        i, j = int(a)-1, int(b)-1
        assert 0 <= i < j < int(size)
        bit = 1 << (j*(j-1)//2+i)
        assert mask & bit == 0
        mask |= bit
    return int(size), mask


@cache
def entry(value):
    return round(Fraction(value)*10**7)


def write_input(data, stream):
    print(len(data["types"]), file=stream)
    for tau, flags, rows, diagonal in zip(data["types"], data["flags"],
                                         data["r_matrices"], data["qdash_matrices"], strict=True):
        k, mask = unpack(tau)
        dim = len(diagonal)
        assert k in (0, 2, 4, 6) and len(rows) == len(flags)
        assert all(d[0] == 1 and not any(d[1:]) for d in diagonal)
        print(k, mask, len(flags), dim, file=stream)
        for name in flags:
            order, flag = unpack(name)
            assert order == (8+k)//2
            print(flag, end=" ", file=stream)
        print(file=stream)
        for row in rows:
            assert len(row) == dim
            print(*(entry(v) if v else 0 for v in row), file=stream)

    hosts = [unpack(h)[1] for h in data["admissible_graphs"]]
    clique = sum(1 << (j*(j-1)//2+i) for i, j in combinations(range(7), 2))
    hosts.extend(clique | (((1 << degree)-1) << 21) for degree in range(8))
    print(len(hosts), *hosts, file=stream)


def main():
    data = load_certificate(HERE/"ppss_g57.json.gz")
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        with (folder/"input").open("w") as stream:
            write_input(data, stream)
        exe = folder/"hosts"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(HERE/"all_hosts.cpp"), "-o", exe], check=True)
        with (folder/"input").open() as stream:
            subprocess.run([exe], stdin=stream, check=True)
    rooted_bounds(Fraction(19779979, 10**11) / Fraction(982563, 10**4),
                  Fraction(186372, 10**15), Fraction(169556, 10**14))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable all exact checks.")
    main()

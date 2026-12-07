"""Write integer candidate data for Lean from the two archived certificates."""
from hashlib import sha256
import lzma
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify_all_hosts import load_certificate, write_input

PINHO_SHA = "6fc1a65ed64022e891261364bb931117d077149fca4574fda3d187d748d516a3"


def prepare(pinho_archive):
    folder = HERE / "generated"
    folder.mkdir(exist_ok=True)
    data = load_certificate(HERE.parent / "ppss_g57.json.gz")
    with (folder / "ppss.txt").open("w") as stream:
        write_input(data, stream)
    hosts = (folder / "ppss.txt").read_text().splitlines()[-1]
    raw = pinho_archive.read_bytes()
    if sha256(raw).hexdigest() != PINHO_SHA:
        raise ValueError("Expected the frozen Pinho round 3 archive")
    lines = iter(lzma.decompress(raw).decode("ascii").splitlines())
    if next(lines).split() != "8 6 1000000000000 340 8280981029 250000000000000 -2".split():
        raise ValueError("Unexpected six-clique certificate header")
    colours = [[], []]
    for _ in range(340):
        t, m, root, count, rank, mode, colour = map(int, next(lines).split())
        if t + 2*m != 8 or mode != 1:
            raise ValueError("Expected ordered roots and two equal tails")
        flags = tuple(map(int, next(lines).split()))
        factors = tuple(tuple(map(int, next(lines).split())) for _ in range(rank))
        if len(flags) != count or any(len(row) != count for row in factors):
            raise ValueError("Invalid factor dimensions")
        colours[colour].append((t, root, flags, factors))
    if list(lines) or len(colours[0]) != 170 or colours[0] != colours[1]:
        raise ValueError("The archived two colours must have identical factors")
    with (folder / "pinho.txt").open("w") as stream:
        print(170, file=stream)
        for t, root, flags, factors in colours[0]:
            print(t, root, len(flags), len(factors), file=stream)
            print(*flags, file=stream)
            for vector in zip(*factors, strict=True):
                print(*vector, file=stream)
        print(hosts, file=stream)
    with TemporaryDirectory() as temp:
        scratch = Path(temp)
        listing = scratch / "hosts.txt"
        listing.write_text(hosts + "\n")
        checker = scratch / "cover"
        subprocess.run(["c++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        HERE / "cover_witness.cpp", "-o", checker], check=True)
        with (folder / "cover.txt").open("w") as out:
            subprocess.run([checker, listing], stdout=out, check=True)
    print("Prepared both sets of integer factors and the eight-vertex hosts.")


def prepare_walk():
    """Steinhaus–Johnson–Trotter adjacent transpositions, checked again in Lean."""
    order = list(range(8))
    direction = [-1] * 8
    packed, moves = [], []
    while True:
        packed.append(sum(value << (3 * pos) for pos, value in enumerate(order)))
        mobile = [(value, pos) for pos, value in enumerate(order)
                  if 0 <= pos + direction[value] < 8 and value > order[pos + direction[value]]]
        if not mobile:
            break
        value, pos = max(mobile)
        new = pos + direction[value]
        order[pos], order[new] = order[new], order[pos]
        moves.append(min(pos, new))
        for larger in range(value + 1, 8):
            direction[larger] *= -1
    assert len(set(packed)) == len(packed) == 40320
    with (HERE / "generated" / "walk.txt").open("w") as stream:
        print(*packed, file=stream)
        print(*moves, file=stream)


if __name__ == "__main__":
    prepare(Path(sys.argv[1]))
    prepare_walk()

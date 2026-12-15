"""Direct, bounded-concurrency Lean build. Run inside lake env, from lean/."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import os
from pathlib import Path
import subprocess
import sys

from fetch_abc import IMPORT, ROOT, TARGET

CORE = ("Definitions", "Sequence", "Upper", "Reduction", "Lower", "Structure")
OUT = ROOT / ".lake/replay"
VENDOR = ROOT / "vendor"


def compile_module(module, *, upstream):
    path = module.replace(".", "/")
    target = OUT / (path + ".olean")
    target.parent.mkdir(exist_ok=True, parents=True)
    args = ["lean", "-j1", "-s65536"]
    if upstream and not module.startswith("Q."):
        args.extend(["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3"])
    env = dict(os.environ)
    env["LEAN_PATH"] = str(OUT) + os.pathsep + env["LEAN_PATH"]
    subprocess.run(args + ["-o", str(target), path + ".lean"], check=True,
                   cwd=VENDOR if upstream else ROOT, env=env)


def dependencies():
    graph = {}
    todo = [TARGET]
    while todo:
        name = todo.pop()
        if name in graph:
            continue
        path = VENDOR / (name.replace(".", "/") + ".lean")
        graph[name] = IMPORT.findall(path.read_text(encoding="utf-8"))
        todo.extend(graph[name])
    if len(graph) != 2511:
        sys.exit("Unexpected dependency graph. Run fetch_abc.py on a clean tree.")
    return graph


def build_abc(jobs):
    graph = dependencies()
    order = TopologicalSorter(graph)
    order.prepare()
    pending, active, done = [], {}, 0
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            pending.extend(order.get_ready())
            while pending and len(active) < jobs:
                module = pending.pop()
                active[pool.submit(compile_module, module, upstream=True)] = module
            for task in wait(active, return_when=FIRST_COMPLETED).done:
                task.result()
                order.done(active.pop(task))
                done += 1
                if done % 100 == 0 or done == len(graph):
                    print(f"Upstream Lean modules checked   {done} / {len(graph)}", flush=True)


def build_local(core_only):
    for name in CORE + (() if core_only else ("Bridge",)):
        print(f"Checking PerfectPowerGaps.{name}", flush=True)
        compile_module("PerfectPowerGaps." + name, upstream=False)
    if not core_only:
        print("Checking PerfectPowerGaps", flush=True)
        compile_module("PerfectPowerGaps", upstream=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="Maximum parallel upstream Lean processes")
    parser.add_argument("--core-only", action="store_true", help="Only the reduction and upper bound")
    args = parser.parse_args()
    if args.jobs < 1 or not os.environ.get("LEAN_PATH"):
        parser.error("Use a positive job count and run inside lake env")
    if not args.core_only:
        build_abc(args.jobs)
    build_local(args.core_only)

"""Replay of a packet's Lean modules with the packet's own sources, flags and report parser.
Modules run in dependency order in a pool. Then k processes each import all modules and split the reports."""
import os, re, runpy, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
V, project, dest, jdir = Path(sys.argv[1]).resolve(), *(Path(p).resolve() for p in sys.argv[2:5])
workers, k = int(sys.argv[5]), int(sys.argv[6])
replay, checker, modules, names = runpy.run_path(str(V))['sources']()
g = replay.__globals__
paths, cmd = checker['dependencies'](project), checker['command']
assert not any(dest.iterdir()) and not any(jdir.iterdir()), 'empty directories required'
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]), LEAN_NUM_THREADS='1')
g['complete_mathlib'](project, dest, env, modules, cmd)
IMPORT = re.compile(r'^import ([\w.]+)$', re.M)
FLAGS = ('-j1', '--trust=0', '-DwarningAsError=true')
def run(name, data, expected):
    path = dest.joinpath(*name.split('.')).with_suffix('.lean')
    path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(data)
    out = cmd(project, 'lean', *FLAGS, '-R', str(dest), '-o', str(path.with_suffix('.olean')), str(path), env=env)
    g['check_reports'](checker, name, out, expected)
    return name
deps = {m: {d for d in IMPORT.findall(c.decode()) if d in modules} for m, (c, _) in modules.items()}
done, live, t0 = set(), {}, time.time()
with ThreadPoolExecutor(workers) as ex:
    while len(done) < len(modules):
        busy = set(live.values())
        for m in modules:
            if m not in done and m not in busy and deps[m] <= done:
                live[ex.submit(run, m, *modules[m])] = m
        for f in wait(live, return_when=FIRST_COMPLETED)[0]:
            live.pop(f); m = f.result(); done.add(m)
            print(len(done), m, len(modules[m][1]), f'{time.time()-t0:.0f}s', flush=True)
order = sorted(names)
def part(i):
    mine = order[i::k]; path = jdir / f'Joint{i}.lean'
    path.write_text(''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in mine))
    out = cmd(project, 'lean', *FLAGS, '-R', str(jdir), str(path), env=env)
    g['check_reports'](checker, f'Joint{i}', out, set(mine)); return len(mine)
with ThreadPoolExecutor(k) as ex: n = sum(ex.map(part, range(k)))
assert n == len(names)
print(f'PASS {len(modules)} modules, {n} individual and joint reports in {k} joint parts, {time.time()-t0:.0f}s', flush=True)

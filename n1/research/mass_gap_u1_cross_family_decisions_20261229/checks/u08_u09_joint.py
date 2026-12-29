"""The joint import, with its 987 reports split over k processes. Every process imports all 152 modules."""
import os, runpy, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
V, project, dest, out, k = Path(sys.argv[1]), Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), Path(sys.argv[4]).resolve(), int(sys.argv[5])
v = runpy.run_path(str(V)); checker, modules, names = v['sources']()
paths, cmd = checker['dependencies'](project), checker['command']
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]), LEAN_NUM_THREADS='1')
order, t0 = sorted(names), time.time()
def part(i):
    mine = order[i::k]; name = f'Joint{i}'; path = out / f'{name}.lean'
    path.write_text(''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in mine))
    text = cmd(project, 'lean', '-j1', '--trust=0', '-DwarningAsError=true', '-R', str(out), str(path), env=env)
    v['check_reports'](checker, name, text, {n: names[n] for n in mine} if isinstance(names, dict) else type(names)(mine))
    print(name, len(mine), f'{time.time()-t0:.0f}s', flush=True); return len(mine)
with ThreadPoolExecutor(k) as ex: n = sum(ex.map(part, range(k)))
assert n == len(names)
print(f'PASS joint import of {len(modules)} modules, {n} reports in {k} parts, {time.time()-t0:.0f}s', flush=True)

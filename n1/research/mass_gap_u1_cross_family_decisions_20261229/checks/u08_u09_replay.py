"""Replay of verify.py's 152 modules. Same sources, flags and report parser, in dependency order,
with a small pool instead of one process. Adds the joint import at the end."""
import os, re, runpy, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
V, project, dest, workers = Path(sys.argv[1]), Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve(), int(sys.argv[4])
v = runpy.run_path(str(V))
checker, modules, names = v['sources']()
paths, cmd = checker['dependencies'](project), checker['command']
assert not any(dest.iterdir()), 'empty overlay required'
env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(dest), *paths]), LEAN_NUM_THREADS='1')
v['complete_mathlib'](project, dest, env, modules, cmd)
def run(name, data, expected):
    path = dest.joinpath(*name.split('.')).with_suffix('.lean')
    path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(data)
    out = cmd(project, 'lean', '-j1', '--trust=0', '-DwarningAsError=true', '-R', str(dest),
              '-o', str(path.with_suffix('.olean')), str(path), env=env)
    v['check_reports'](checker, name, out, expected)
    return name
deps = {m: {d for d in v['IMPORT'].findall(c.decode()) if d in modules} for m, (c, _) in modules.items()}
done, live, t0 = set(), {}, time.time()
with ThreadPoolExecutor(workers) as ex:
    while len(done) < len(modules):
        for m in modules:
            if m not in done and m not in live.values() and deps[m] <= done:
                live[ex.submit(run, m, *modules[m])] = m
        fin, _ = wait(live, return_when=FIRST_COMPLETED)
        for f in fin:
            live.pop(f); m = f.result(); done.add(m)
            print(len(done), m, len(modules[m][1]), f'{time.time()-t0:.0f}s', flush=True)
joint = ''.join(f'import {m}\n' for m in modules) + ''.join(f'#print axioms {n}\n' for n in sorted(names))
run('PositiveHistoryJoint', joint.encode(), names)
print(f'PASS {len(modules)} modules, {len(names)} individual and joint reports, {time.time()-t0:.0f}s', flush=True)

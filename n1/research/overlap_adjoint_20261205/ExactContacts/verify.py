"""Lean 4.19.0 replay for ExactContacts. See README.md. Requires Python 3.10+."""
import argparse
import concurrent.futures as futures
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FORMAL = ROOT / 'n1/research/mass_gap_formal_20261227'
GOT = ROOT / 'n1/research/gap_of_theory_20261227'
MANIFEST = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
REPLAY = "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9"
LIB = {"Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "ImportGraph",
       "LeanSearchClient", "Plausible", "Cli", "Lean", "Init", "Std"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def ensure(p, message):
    if not p:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(f):
    return digest(f.read_bytes())


def namefile(name):
    ensure(re.fullmatch(r'[\w.]+', name) and all(name.split('.')), f'invalid module {name}')
    return Path(*name.split('.')).with_suffix('.lean')


def read(upstream_only=False):
    """Check both the unmodified file and the actual input to Lean."""
    changes = json.loads((HERE / 'compat.json').read_bytes())
    files = {}
    for row in (HERE / 'sources.tsv').read_text().splitlines():
        k, path, raw, target = row.split('\t')
        file = (ROOT / path).resolve()
        ensure(k not in files and file.is_relative_to(ROOT) and file.suffix == '.lean', row)
        data = file.read_bytes()
        ensure(digest(data) == raw, f'upstream change at {path}')
        if target != '-':
            lines = data.decode().splitlines(keepends=True)
            last = len(lines)
            for start, stop, part in reversed(changes.pop(k)):
                ensure(0 <= start <= stop <= last, k)
                lines[start:stop] = part
                last = start
            data = ''.join(lines).encode()
            ensure(digest(data) == target, f'compatibility change in {k}')
        files[k] = data
    ensure(not changes, 'unaccounted edits')
    if not upstream_only:
        for p in sorted(HERE.glob('*.lean')):
            k = 'ExactContacts.' + p.stem
            ensure(k not in files, k)
            files[k] = p.read_bytes()
            plain = re.sub(r'/-.*?-/|--[^\n]*', ' ', files[k].decode(), flags=re.S)
            ensure(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|extern|'
                                 r'implemented_by|run_tac|run_cmd|run_meta|elab|initialize|'
                                 r'debug|reduceNat|reduceBool|ofReduceBool|ofReduceNat)\b', plain), k)
            ensure(set(re.findall(r'\bset_option\s+(\S+)', plain)) <=
                   {'maxHeartbeats', 'synthInstance.maxHeartbeats', 'maxRecDepth'}, k)
    edges = {}
    for k, data in files.items():
        namefile(k)
        ensure(k.split('.')[0] not in LIB, k)
        text = re.sub(r'/-.*?-/|--[^\n]*', ' ', data.decode(), flags=re.S)
        edges[k] = [x for x in re.findall(r'^import\s+(\S+)', text, re.M)
                    if x.split('.')[0] not in LIB]
        ensure(all(x in files for x in edges[k]), f'{k}: missing {set(edges[k]) - files.keys()}')
    return files, edges


def toolchain(env):
    lean = Path(subprocess.check_output(['lean', '--print-prefix'], cwd=env, text=True).strip()) / 'bin/lean'
    version = subprocess.check_output([lean, '--version'], text=True).strip()
    ensure('version 4.19.0,' in version and '6caaee842e94' in version, version)
    manifest = FORMAL / 'lake-manifest.json'
    ensure(sha(manifest) == MANIFEST and sha(env / manifest.name) == MANIFEST, 'lake-manifest.json')
    libs = []
    for pkg in json.loads(manifest.read_bytes())['packages']:
        p = env / '.lake/packages' / pkg['name']
        rev = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=p, text=True).strip()
        ensure(rev == pkg['rev'], f'package mismatch at {p}')
        d = p / '.lake/build/lib/lean'
        if d.is_dir():
            libs.append(d.resolve())
    ensure(any((p / 'Mathlib.olean').is_file() for p in libs), 'Mathlib missing')
    print(version, flush=True)
    return lean, sorted(libs)


def environment(paths):
    e = {k: v for k, v in os.environ.items() if not k.startswith('LEAN')}
    e.update(LEAN_PATH=os.pathsep.join(map(str, paths)), LEAN_NUM_THREADS='1')
    return e


def flags(k):
    return ['-j1', '--trust=0'] + (['-DsynthInstance.maxHeartbeats=400000', '-DmaxHeartbeats=1000000']
                                   if k == 'SectorGap.JetClassical' else [])


def index(records):
    return digest(json.dumps(records, sort_keys=True, separators=(',', ':')).encode())


def compile_graph(stage, files, edges, lean, libs, jobs, resume):
    """Optional resumption trusts the local build owner. The final kernel pass is always fresh."""
    logs = stage / 'reports'
    logs.mkdir(exist_ok=True)
    env = environment([stage, *libs])
    outputs = {}
    started = time.monotonic()
    scheduled = 0
    compiled = 0
    def log(*xs):
        print(int(time.monotonic() - started), *xs, flush=True)

    def build(k):
        rel = namefile(k)
        f = stage / rel
        o = f.with_suffix('.olean')
        report = logs / (k + '.json')
        txt = logs / (k + '.log')
        cmd = [str(lean), *flags(k), '-o', str(rel.with_suffix('.olean')), str(rel)]
        # The recursive fingerprint includes every transitive import, even when
        # an immediate predecessor happens to compile to the same bytes.
        source = {'sha256': digest(files[k]), 'deps': {q: outputs[q] for q in edges[k]},
                  'command': cmd[1:], 'library': MANIFEST}
        if resume and all(x.is_file() for x in (f, o, report, txt)):
            old = json.loads(report.read_bytes())
            if (old['inputs'] == source and sha(f) == source['sha256'] and
                    sha(o) == old['object'] and sha(txt) == old['log']):
                return index(old), False
        f.parent.mkdir(exist_ok=True, parents=True)
        f.write_bytes(files[k])
        o.unlink(missing_ok=True)
        p = subprocess.run(cmd, env=env, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        txt.write_bytes(p.stdout)
        out = p.stdout.decode()
        ensure(p.returncode == 0 and o.exists() and "declaration uses 'sorry'" not in out and
               'sorryAx' not in out, f'{k}\n{out[-3500:]}')
        ensure(sha(f) == source['sha256'], k)
        if k.startswith('ExactContacts.'):
            ensure('warning:' not in out, f'{k}\n{out[-3500:]}')
        record = {'inputs': source, 'object': sha(o), 'log': sha(txt)}
        report.write_text(json.dumps(record, sort_keys=True) + '\n')
        return index(record), True

    g = TopologicalSorter(edges)
    g.prepare()
    tasks, pending, bad = {}, set(), set()
    log('modules', len(files), 'jobs', jobs)
    with futures.ThreadPoolExecutor(jobs) as pool:
        while g.is_active():
            pending.update(g.get_ready())
            active = jobs
            if (stage / 'jobs').is_file():
                active = max(1, min(jobs, int((stage / 'jobs').read_text())))
            for k in sorted(pending, key=lambda x: (x.startswith('ExactContacts.'),x))[:max(0, active-len(tasks))]:
                pending.remove(k)
                tasks[pool.submit(build, k)] = k
                scheduled += 1
            if not tasks:
                break
            for task in futures.wait(tasks, return_when=futures.FIRST_COMPLETED)[0]:
                k = tasks.pop(task)
                try:
                    outputs[k], changed = task.result()
                except Exception as exc:
                    log('ERROR', k, str(exc))
                    bad.add(k)
                    continue
                compiled += int(changed)
                g.done(k)
                if len(outputs) % 50 == 0:
                    log('checked', len(outputs), 'built', compiled, k)
    ensure(not bad and len(outputs) == scheduled == len(files), f'failed {sorted(bad)}, verified {len(outputs)}')
    log('verified', len(outputs), 'compiled', compiled, 'reused', len(files)-compiled)
    return outputs


STATEMENT = {
    'GoT.Defs': 'd2638ef024f250ff79caca7730c4ebfb537a1ebbeca669d30977ea5e45cb9465',
    'GoT.Stmt.Root': 'c81ffbce9e56bb094aaafa7ea72a625be9564cdaa58fa501eee2ad3e5ac5c079',
}
# Exact field lists of the three propositions. Test the elaborated structures.
ESTIMATES = ('manyFields reflectionPositive derivatives wordRotation latticeRotations '
             'fluxFormula sectorFreeLimit stagedFrame charged expansionBound wardBeside '
             'stressWard measuredLaw signal periodicEstimate nullOnP sameExpansion').split()
PRICES = [x for x in ESTIMATES if x != 'derivatives']
FIELDS = {'Estimates': ESTIMATES, 'Prices': PRICES,
          'Requirements': ['wardBeside', *[x for x in PRICES if x != 'wardBeside']]}


def audit_sources():
    ensure(sha(GOT / 'Replay.lean') == REPLAY, 'unexpected kernel replay prefix')
    header = (GOT / 'Replay.lean').read_text().split('\ndef main (args : List String)', 1)
    ensure(len(header) == 2, 'missing replay entry')
    replay = (header[0] + '\n' + (HERE / 'kernel.lean.in').read_text()).encode()
    roots = (HERE / 'roots.txt').read_text().splitlines()
    ensure(len(roots) == len(set(roots)) and roots[:1] == ['GoT.gapOfTheory'], 'root list')
    ensure(all(re.fullmatch(r'ExactContacts\.[a-zA-Z0-9_.]+', k) for k in roots[1:]), 'root name')
    shape = (HERE / 'shape.lean.in').read_text() + ''.join(
        f'#check {k}\n#print axioms {k}\n' for k in roots)
    return roots, shape.encode(), replay


def bundled(stage, name, cmd, cwd, env):
    log = stage / (name + '.log')
    print('checking', name, flush=True)
    with log.open('wb') as stream:
        rc = subprocess.run(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
    out = log.read_text()
    ensure(rc == 0 and 'error:' not in out and 'warning:' not in out, f'{name} {rc}\n{out[-3500:]}')
    return out


def check_shape(out, roots):
    fields = dict(re.findall(r'^fields ExactContacts\.(\w+) #\[(.+)\]$', out, re.M))
    ensure({k: s.split(', ') for k, s in fields.items()} == FIELDS, 'field change')
    rows = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M)
    ensure([n for n, _ in rows] == roots, 'missing or reordered axiom reports')
    for k, ax in rows:
        ensure(set(ax.split(', ')) <= AXIOMS, f'{k} uses {ax}')


def finish(stage, files, edges, lean, libs, paths, records):
    import tempfile
    seen = set()
    todo = ['ExactContacts.All']
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo.extend(edges[name])
    ensure(seen == set(files), f'unreachable modules {sorted(set(files)-seen)}')
    roots, shape, replay = audit_sources()
    with tempfile.TemporaryDirectory(prefix='contact-', dir=stage.parent) as fresh:
        work = Path(fresh)
        apart = work / 'independent'
        # No project .olean on LEAN_PATH for either independent statement file.
        for name, expected in STATEMENT.items():
            ensure(paths[name] == expected, f'statement {name}')
            src = namefile(name)
            obj = src.with_suffix('.olean')
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(files[name])
            bundled(stage, name, [lean, *flags(name), '-o', obj, src],
                    apart, environment([apart, *libs]))
            ensure(sha(apart / obj) == sha(stage / obj), f'separate object of {name}')
        (work / 'Shape.lean').write_bytes(shape)
        printed = bundled(stage, 'shape', [lean, '-j1', '--trust=0', 'Shape.lean'], work,
                          environment([stage, *libs]))
        check_shape(printed, roots)
        print('single import', len(roots), 'reports, field counts',
              [len(fs) for fs in FIELDS.values()], flush=True)
        (work / 'Kernel.lean').write_bytes(replay)
        (work / 'claims.txt').write_text(''.join(k + '\n' for k in roots))
        (work / 'modules.txt').write_text(''.join(k + '\n' for k in sorted(files)))
        # Load only Lean here. All other objects are read as data, including Mathlib.
        env = environment([])
        env.pop('LEAN_PATH')
        env['LEAN_ABORT_ON_PANIC'] = '1'
        out = bundled(stage, 'kernel',
                      [lean, '-j1', '--run', 'Kernel.lean', stage, apart, 'modules.txt',
                       'claims.txt', lean.parents[1] / 'lib/lean', *libs], work, env)
    print(out, end='', flush=True)
    m = re.search(r'^local declarations (\d+), theorem constants (\d+), audited names (\d+), '
                  r'compiler helpers (\d+)$', out, re.M)
    n = re.search(r'^replay: (\d+) project modules, (\d+) in all; (\d+) constants$', out, re.M)
    ensure(m and n and int(m[3]) == len(roots) and int(n[1]) == len(files), 'replay scope')
    ensure(out.endswith('kernel accepts all local safe declarations and GoT.gapOfTheory : '
                        'GoT.Stmt.Root, axioms #[propext, Classical.choice, Quot.sound]\n'), 'replay')
    ensure(read() == (files, edges) and audit_sources() == (roots, shape, replay),
           'sources changed during check')
    for k in files:
        f = stage / namefile(k)
        obj = f.with_suffix('.olean')
        report = json.loads((stage / 'reports' / (k + '.json')).read_bytes())
        ensure(index(report) == records[k] and sha(f) == paths[k] and sha(obj) == report['object']
               and sha(stage / 'reports' / (k + '.log')) == report['log'], f'changed input {k}')
    result = {
        'sources': index(paths), 'reports': index(records), 'replay': digest(replay),
        'driver': sha(HERE / 'verify.py'), 'independent_statements': STATEMENT,
        'shape': digest(shape), 'shape_output': sha(stage / 'shape.log'),
        'kernel_output': sha(stage / 'kernel.log'), 'lean': '4.19.0+6caaee842e94',
        'modules': len(files), 'local_modules': sum(k.startswith('ExactContacts.') for k in files),
        'field_counts': {k: len(v) for k, v in FIELDS.items()},
        'local_safe_declarations': int(m[1]), 'local_theorem_constants': int(m[2]),
        'audited_names': len(roots), 'unused_compiler_helpers': int(m[4]),
        'all_modules': int(n[2]), 'replayed_constants': int(n[3]), 'axioms': sorted(AXIOMS),
    }
    (stage / 'verified.json').write_text(json.dumps(result, indent=2, sort_keys=True) + '\n')
    print('PASS', json.dumps(result, sort_keys=True), flush=True)


def main():
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument('--env', type=Path, default=FORMAL)
    a.add_argument('--out', type=Path)
    a.add_argument('--jobs', type=int, default=2)
    a.add_argument('--upstream-only', action='store_true')
    a.add_argument('--resume', action='store_true')
    a.add_argument('--sources-only', action='store_true')
    opts = a.parse_args()
    files, edges = read(opts.upstream_only)
    paths = {k: digest(b) for k, b in files.items()}
    print('sources', len(files), index(paths), flush=True)
    if opts.sources_only:
        return
    if opts.out is None:
        a.error('--out is required except with --sources-only')
    stage = opts.out.resolve()
    lean, libs = toolchain(opts.env.resolve())
    stage.mkdir(parents=True, exist_ok=opts.resume)
    ensure(not any(p.is_symlink() for p in stage.rglob('*')), 'no symlinks permitted in stage')
    ensure(not any(p.suffix == '.olean' and '.'.join(p.relative_to(stage).with_suffix('').parts)
                   not in files for p in stage.rglob('*.olean')), 'unexpected object')
    (stage / 'verified.json').unlink(missing_ok=True)
    records = compile_graph(stage, files, edges, lean, libs, opts.jobs, opts.resume)
    (stage / 'build.json').write_text(json.dumps({'sources': index(paths), 'reports': index(records),
                                                 'modules': len(records)}, sort_keys=True) + '\n')
    if not opts.upstream_only:
        finish(stage, files, edges, lean, libs, paths, records)


if __name__ == '__main__':
    main()

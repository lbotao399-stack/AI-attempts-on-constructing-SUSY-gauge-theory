"""Check declared Lake target closures against the authenticated October release inventory."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import tomllib

SOURCE_HASH = '1ee2d290dfa6786ccd7888a4db7be48cbb55aad72a53e2533b2e1834b2ff1bb8'
LAKE_HASH = '059b094901a965a455f46956a99f2f860aecf99b1d3e86d3eb51b8ed858bfe26'
OBJECT_HASH = '423f27512e6533da940e4e5893034bfd713a7fbeb086dd6b5f09547f23cf7ffc'


def header_imports(source):
    result = set()
    depth = 0
    for line in source.splitlines():
        parts = []
        i = 0
        while i < len(line):
            pair = line[i:i + 2]
            if pair == '/-':
                depth += 1
                parts.append(' ')
                i += 2
            elif depth and pair == '-/':
                depth -= 1
                i += 2
            elif not depth and pair == '--':
                break
            else:
                if not depth:
                    parts.append(line[i])
                i += 1
        line = ''.join(parts).strip()
        if not line or line in {'module', 'prelude'}:
            continue
        directive = re.fullmatch(r'(?:(?:public|private|meta|all)\s+)*import\s+([\w.\s]+)', line)
        if not directive:
            if re.match(r'(?:(?:public|private|meta|all)\s+)*import\b', line):
                raise ValueError(f'Unsupported import syntax: {line}')
            break
        result.update(directive[1].split())
    return result


def compiled_imports(data):
    """Read ModuleData.imports and each Import.module from this pinned Lean format."""
    def require(condition):
        if not condition:
            raise ValueError('Unexpected serialized import record')

    def word(offset):
        return struct.unpack_from('<Q', data, offset)[0]

    def header(offset):
        require(96 <= offset and offset % 8 == 0 and offset + 8 <= len(data))
        return struct.unpack_from('<iHBB', data, offset)

    require(data[:80] == b'olean\x02\x014.32.0'.ljust(40, b'\0') +
            b'8c9756b28d64dab099da31a4c09229a9e6a2ef35')
    base = word(80)
    module = word(88) - base
    require(header(module) == (0, 56, 5, 0))
    array = word(module + 8) - base
    require(header(array) == (0, 1, 0, 246))
    count = word(array + 8)
    require(count == word(array + 16) and array + 24 + 8 * count <= len(data))
    imports = set()
    for i in range(count):
        item = word(array + 24 + 8 * i) - base
        require(header(item) == (0, 24, 1, 0))
        name = word(item + 8)
        labels = []
        while name != 1:  # Name.anonymous
            offset = name - base
            require(header(offset) == (0, 32, 2, 1))  # Name.str
            string = word(offset + 16) - base
            require(header(string) == (0, 1, 0, 249))
            size = word(string + 8)
            start = string + 32
            require(0 < size == word(string + 16) and start + size <= len(data)
                    and data[start + size - 1] == 0)
            labels.append(data[start:start + size - 1].decode('utf-8'))
            prefix = word(offset + 8)
            require(prefix < name)
            name = prefix
        require(labels)
        imports.add('.'.join(reversed(labels)))
    return imports


def closure(roots, imports):
    seen = set()
    todo = list(roots)
    while todo:
        mod = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        todo.extend(dep for dep in imports[mod] if dep in imports)
    return seen


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('package', type=Path)
    p.add_argument('release_objects', type=Path)
    p.add_argument('output', type=Path)
    args = p.parse_args()
    release_manifest = hashlib.sha256()
    compiled = {}
    names = sorted(file.relative_to(args.release_objects).as_posix()
                   for file in args.release_objects.rglob('*.olean'))
    for filename in names:
        module = filename[:-6].replace('/', '.')
        data = (args.release_objects / filename).read_bytes()
        release_manifest.update(f'{hashlib.sha256(data).hexdigest()}  {filename}\n'.encode())
        compiled[module] = compiled_imports(data)
    if release_manifest.hexdigest() != OBJECT_HASH or len(compiled) != 9470:
        raise ValueError('Unexpected released object inventory')
    objects = set(compiled)
    source_manifest = args.package / 'provenance/october-import.json'
    if hashlib.sha256(source_manifest.read_bytes()).hexdigest() != SOURCE_HASH:
        raise ValueError('Unexpected October source manifest')
    entries = json.loads(source_manifest.read_text())['included']
    imports = {}
    for entry in entries:
        path = Path(entry['path'])
        if path.suffix != '.lean':
            continue
        name = '.'.join(path.relative_to('submission').with_suffix('').parts)
        raw = (args.package / path).read_bytes()
        if len(raw) != entry['bytes'] or hashlib.sha256(raw).hexdigest() != entry['sha256']:
            raise ValueError(f'Module source integrity failure: {name}')
        imports[name] = header_imports(raw.decode())
    lakefile = args.package / 'submission/lakefile.toml'
    if hashlib.sha256(lakefile.read_bytes()).hexdigest() != LAKE_HASH:
        raise ValueError('Unexpected lakefile')
    for name in compiled:
        if compiled[name] != (imports[name] | {'Init'}):
            raise ValueError(f'Object and source direct imports differ for {name}: '
                             f'{sorted(compiled[name])}, {sorted(imports[name])}')
    configuration = tomllib.loads(lakefile.read_text())
    targets = configuration['defaultTargets']
    if targets != ['WilsonReference', 'WilsonConstruction']:
        raise ValueError('Unexpected default target list')
    roots = {entry['name']: entry['roots'] for entry in configuration['lean_lib'] if entry['name'] in targets}
    by_target = {name: closure(roots[name], imports) for name in targets}
    combined = set.union(*by_target.values())
    if combined != objects:
        raise ValueError(f'Closure differences: {sorted(objects-combined)}; {sorted(combined-objects)}')
    record = dict(status='passed', source_modules=len(imports), release_objects=len(objects),
                  source_and_compiled_module_import_sets_checked=len(compiled),
                  target_roots=roots, target_closure_sizes={k: len(v) for k, v in by_target.items()},
                  individual_solution_closure_size=len(closure(['Solution'], imports)),
                  individual_concrete_su2_closure_size=len(closure(['ConcreteSU2'], imports)),
                  target_closure_overlap=len(set.intersection(*by_target.values())),
                  combined_closure_size=len(combined), release_objects_outside_combined_closure=[],
                  closure_modules_outside_release=[], local_sources_outside_release=sorted(imports.keys()-objects),
                  release_manifest_sha256=OBJECT_HASH,
                  source_manifest_sha256=hashlib.sha256(source_manifest.read_bytes()).hexdigest(),
                  lakefile_sha256=hashlib.sha256(lakefile.read_bytes()).hexdigest(),
                  script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    args.output.write_text(json.dumps(record, indent=2) + '\n')
    print(json.dumps(record))


if __name__ == '__main__':
    main()

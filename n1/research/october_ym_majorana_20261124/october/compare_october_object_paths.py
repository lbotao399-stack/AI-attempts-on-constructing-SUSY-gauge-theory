"""Account for every byte of public Lean 4.32.0 October objects after source-path relocation."""
import argparse
import hashlib
import json
from pathlib import Path
import struct

OCTOBER_MANIFEST = '423f27512e6533da940e4e5893034bfd713a7fbeb086dd6b5f09547f23cf7ffc'
RELEASE_ROOT = '/home/scott/OpenAI-YM-20261028'
FILE_HEADER = b'olean\x02\x014.32.0'.ljust(40, b'\0') + b'8c9756b28d64dab099da31a4c09229a9e6a2ef35'
WORD = struct.Struct('<Q')
OBJECT_HEADER = struct.Struct('<iHBB')
STRING_HEADER = struct.Struct('<iHBBQQQ')


def align(size):
    return (size + 7) & ~7


def string_object(path):
    data = path.encode('utf-8') + b'\0'
    header = STRING_HEADER.pack(0, 1, 0, 249, len(data), len(data), len(path))
    return header + data.ljust(align(len(data)), b'\0')


def reject_forward_words(source, stop, lower, upper):
    """Conservatively reject any aligned prefix word pointing at the shifted suffix."""
    for block in range(lower >> 16, ((upper - 1) >> 16) + 1):
        high = block.to_bytes(6, 'little')
        start = 96
        while True:
            pos = source.find(high, start, stop)
            if pos < 0:
                break
            start = pos + 1
            if pos >= 98 and pos % 8 == 2 and lower <= WORD.unpack_from(source, pos - 2)[0] < upper:
                raise ValueError('Prefix contains a forward-address word')


def predict_rebuild(source, original_path, rebuilt_path):
    """Produce the entire predicted local object from authenticated bytes and two paths."""
    if source[:80] != FILE_HEADER:
        raise ValueError('Unexpected compact-region file header')
    base, root = struct.unpack_from('<QQ', source, 80)
    original, local = string_object(original_path), string_object(rebuilt_path)
    pos = source.find(original, 96)
    if pos < 96 or pos % 8 or source.find(original, pos + 1) >= 0:
        raise ValueError('Expected exactly one aligned source path object')
    start = pos + len(original)
    delta = len(local) - len(original)
    reject_forward_words(source, pos, base + start, base + len(source))
    suffix = bytearray(source[start:])
    # The serialized root must reach the path and each parsed suffix object through
    # constructor or array pointer slots. This excludes header-shaped bytes within scalars.
    links = {base + pos: []}
    adjustments = 0
    offset = start
    while offset < len(source):
        children = []
        links[base + offset] = children
        rc, size, fields, tag = OBJECT_HEADER.unpack_from(source, offset)
        if rc:
            raise ValueError('Unexpected reference count in compact region')
        first, count = 8, 0
        if tag <= 243:
            count = fields
            if size < 8 + 8 * fields:
                raise ValueError('Constructor too small for its pointer fields')
        elif tag == 246:
            count, capacity = struct.unpack_from('<QQ', source, offset + 8)
            if count != capacity:
                raise ValueError('Unpacked array')
            first, size = 24, 24 + 8 * count
        elif tag == 248:
            length, capacity = struct.unpack_from('<QQ', source, offset + 8)
            if length != capacity:
                raise ValueError('Unpacked scalar array')
            size = align(24 + fields * capacity)
        elif tag == 249:
            length, capacity = struct.unpack_from('<QQ', source, offset + 8)
            if length != capacity:
                raise ValueError('Unpacked string')
            size = align(32 + capacity)
        else:
            raise ValueError(f'Unsupported compact-region object tag {tag}')
        if size % 8 or offset + size > len(source):
            raise ValueError('Malformed compact-region object span')
        for index in range(count):
            slot = offset + first + 8 * index
            value, = WORD.unpack_from(source, slot)
            if value == base + pos:
                children.append(value)
            elif value % 2 == 0 and base + start <= value < base + len(source):
                children.append(value)
                WORD.pack_into(suffix, slot - start, value + delta)
                adjustments += int(delta != 0)
        offset += size
    if root == base + pos:
        raise ValueError('Expected the module root in the suffix')
    seen, todo = set(), [root]
    while todo:
        target = todo.pop()
        if target in seen:
            continue
        if target not in links:
            raise ValueError('Pointer does not target a parsed compact-region object')
        seen.add(target)
        todo.extend(links[target])
    if len(seen) != len(links):
        raise ValueError('Path or suffix object unreachable from the serialized root')
    result = b''.join((source[:88], WORD.pack(root + delta), source[96:pos], local, suffix))
    return result, adjustments + int(delta != 0)


def verify_relocation(release, rebuilt, original_path, rebuilt_path):
    predicted, adjustments = predict_rebuild(release, original_path, rebuilt_path)
    if predicted != rebuilt:
        raise ValueError('Rebuilt file differs from predicted relocated bytes')
    return adjustments


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('release_objects', type=Path)
    p.add_argument('rebuilt_objects', type=Path)
    p.add_argument('rebuilt_source_root', help='Absolute source root recorded by the Lean compiler')
    p.add_argument('output', type=Path)
    p.add_argument('--release-source-root', default=RELEASE_ROOT,
                   help='Original source root recorded in the authenticated archive')
    p.add_argument('--in-progress', action='store_true')
    args = p.parse_args()
    if not all(Path(root).is_absolute() for root in (args.release_source_root, args.rebuilt_source_root)):
        raise ValueError('Expected absolute source roots')
    names = sorted(file.relative_to(args.release_objects).as_posix()
                   for file in args.release_objects.rglob('*.olean'))
    if len(names) != 9470:
        raise ValueError('Unexpected October release object count')
    byte_identical = relocated = missing = pointers = 0
    release_manifest = hashlib.sha256()
    rebuilt_manifest = hashlib.sha256()
    for name in names:
        release = (args.release_objects / name).read_bytes()
        release_hash = hashlib.sha256(release).hexdigest()
        release_manifest.update(f'{release_hash}  {name}\n'.encode())
        rebuilt_file = args.rebuilt_objects / name
        if not rebuilt_file.is_file():
            missing += 1
            continue
        built = rebuilt_file.read_bytes()
        rebuilt_hash = hashlib.sha256(built).hexdigest()
        rebuilt_manifest.update(f'{rebuilt_hash}  {name}\n'.encode())
        if built == release:
            byte_identical += 1
            continue
        lean_name = Path(name).with_suffix('.lean').as_posix()
        try:
            adjusted = verify_relocation(release, built, f'{args.release_source_root}/{lean_name}',
                                         f'{args.rebuilt_source_root}/{lean_name}')
        except ValueError as exc:
            raise ValueError(f'{name}: {exc}') from exc
        pointers += adjusted
        relocated += 1
    if release_manifest.hexdigest() != OCTOBER_MANIFEST:
        raise ValueError('Unexpected October public object manifest')
    if missing and not args.in_progress:
        raise ValueError(f'{missing} source objects missing')
    record = dict(status='partial' if missing else 'passed', release_objects=len(names),
                  source_objects_checked=byte_identical + relocated, byte_identical=byte_identical,
                  different_only_by_source_path_and_pointers=relocated, missing=missing,
                  serialized_pointer_adjustments=pointers,
                  release_source_root_sha256=hashlib.sha256(args.release_source_root.encode()).hexdigest(),
                  rebuilt_source_root_sha256=hashlib.sha256(args.rebuilt_source_root.encode()).hexdigest(),
                  release_manifest_sha256=release_manifest.hexdigest(),
                  present_source_objects_manifest_sha256=rebuilt_manifest.hexdigest(),
                  comparison_script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  scope='Complete public .olean bytes including every extension payload and padding. '
                        'For unequal files the sole input transformation replaces one source-path '
                        'string and adjusts the affected serialized constructor/array and root pointers.')
    temp = args.output.with_suffix('.json.tmp')
    temp.write_text(json.dumps(record, indent=2) + '\n')
    temp.replace(args.output)
    print(json.dumps(record))


if __name__ == '__main__':
    main()

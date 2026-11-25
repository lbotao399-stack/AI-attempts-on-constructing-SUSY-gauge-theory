"""Commit the predicted full source-rebuild object manifest from release bytes alone."""
import argparse
import hashlib
import json
from pathlib import Path

import compare_october_object_paths as comparison


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('release_objects', type=Path)
    p.add_argument('rebuilt_source_root', help='Absolute source root recorded by the target compiler')
    p.add_argument('output', type=Path)
    p.add_argument('--release-source-root', default=comparison.RELEASE_ROOT)
    args = p.parse_args()
    if not all(Path(root).is_absolute() for root in (args.release_source_root, args.rebuilt_source_root)):
        raise ValueError('Expected absolute source roots')
    names = sorted(file.relative_to(args.release_objects).as_posix()
                   for file in args.release_objects.rglob('*.olean'))
    if len(names) != 9470:
        raise ValueError('Unexpected October release module count')
    release_manifest = hashlib.sha256()
    expected_manifest = hashlib.sha256()
    relocated = pointers = 0
    for name in names:
        source = (args.release_objects / name).read_bytes()
        original_hash = digest(source)
        release_manifest.update(f'{original_hash}  {name}\n'.encode())
        lean = Path(name).with_suffix('.lean').as_posix()
        original_path = f'{args.release_source_root}/{lean}'
        # Require the complete canonical path to be a reachable serialized string
        # if it occurs as bytes anywhere. Otherwise carry the original file across.
        if original_path.encode() in source:
            predicted, adjusted = comparison.predict_rebuild(source, original_path,
                                                            f'{args.rebuilt_source_root}/{lean}')
            expected_hash = digest(predicted)
            relocated += int(expected_hash != original_hash)
            pointers += adjusted
        else:
            expected_hash = original_hash
        expected_manifest.update(f'{expected_hash}  {name}\n'.encode())
    if release_manifest.hexdigest() != comparison.OCTOBER_MANIFEST:
        raise ValueError('Unexpected October release manifest digest')
    record = dict(status='predicted', release_objects=len(names), source_objects_read=0,
                  predicted_byte_identical=len(names) - relocated,
                  predicted_byte_different_by_path_relocation=relocated,
                  predicted_serialized_pointer_adjustments=pointers,
                  release_source_root_sha256=digest(args.release_source_root.encode()),
                  rebuilt_source_root_sha256=digest(args.rebuilt_source_root.encode()),
                  release_manifest_sha256=release_manifest.hexdigest(),
                  predicted_source_objects_manifest_sha256=expected_manifest.hexdigest(),
                  comparison_script_sha256=digest(Path(comparison.__file__).read_bytes()),
                  prediction_script_sha256=digest(Path(__file__).read_bytes()))
    target = args.output.with_suffix('.json.tmp')
    target.write_text(json.dumps(record, indent=2) + '\n')
    target.replace(args.output)
    print(json.dumps(record))


if __name__ == '__main__':
    main()

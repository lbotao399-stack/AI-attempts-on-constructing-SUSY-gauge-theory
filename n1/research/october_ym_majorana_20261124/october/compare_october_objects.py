"""Compare a source build with all public Lean objects in the authenticated October release."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

RELEASE_MANIFEST = "423f27512e6533da940e4e5893034bfd713a7fbeb086dd6b5f09547f23cf7ffc"
RELEASE_COUNT = 9470


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_declarations(args, names):
    output = subprocess.check_output([args.comparer, args.release, args.build, *names],
                                     text=True, timeout=180)
    reports = {}
    for line in output.splitlines():
        verdict, count, name = line.split(" ", 2)
        if verdict != "MATCH" or name in reports:
            raise ValueError(f"Unexpected comparison output: {line}")
        reports[name] = int(count)
    if list(reports) != names:
        raise ValueError("Missing or reordered module comparison")
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("release", type=Path, help="October archive public object directory")
    parser.add_argument("build", type=Path, help="Independent source build public object directory")
    parser.add_argument("comparer", type=Path, help="Executable compiled from CompareOctoberDeclarations.lean")
    parser.add_argument("output", type=Path, help="Destination for the JSON receipt")
    parser.add_argument("--in-progress", action="store_true", help="Report a partial source build")
    args = parser.parse_args()
    args.comparer = args.comparer.resolve(strict=True)
    objects = sorted(path.relative_to(args.release).as_posix() for path in args.release.rglob("*.olean"))
    if len(objects) != RELEASE_COUNT:
        raise ValueError(f"Expected {RELEASE_COUNT} release objects, found {len(objects)}")
    manifest = hashlib.sha256()
    compared = hashlib.sha256()
    batch = []
    build_hashes = {}
    batch_bytes = 0
    distinct = []
    missing = 0
    equal = 0
    for name in objects:
        release_file = args.release / name
        release_hash = digest(release_file)
        manifest.update(f"{release_hash}  {name}\n".encode())
        build_file = args.build / name
        if not build_file.is_file():
            missing += 1
            continue
        build_hash = digest(build_file)
        compared.update(f"{build_hash}  {name}\n".encode())
        if release_hash == build_hash:
            equal += 1
        else:
            build_hashes[name] = build_hash
            batch.append(name)
            batch_bytes += release_file.stat().st_size + build_file.stat().st_size
            if batch_bytes >= 32 * 1024**2:
                distinct.extend(check_declarations(args, batch).items())
                batch = []
                batch_bytes = 0
    if batch:
        distinct.extend(check_declarations(args, batch).items())
    for name, _ in distinct:
        if digest(args.build / name) != build_hashes[name]:
            raise ValueError(f"Source object changed during declaration comparison: {name}")
    if manifest.hexdigest() != RELEASE_MANIFEST:
        raise ValueError("October archive object manifest differs from the verified release")
    if missing and not args.in_progress:
        raise ValueError(f"The source build lacks {missing} release objects")
    record = {
        "status": "partial" if missing else "passed",
        "submission_revision": "3456e5e75cf8d4cd558955a5c7638fba2d68f464",
        "release_manifest_sha256": manifest.hexdigest(),
        "present_source_objects_manifest_sha256": compared.hexdigest(),
        "comparer_binary_sha256": digest(args.comparer),
        "comparison_script_sha256": digest(Path(__file__)),
        "equality_source_sha256": digest(Path(__file__).with_name("OctoberObjectEquality.lean")),
        "comparer_source_sha256": digest(Path(__file__).with_name("CompareOctoberDeclarations.lean")),
        "release_objects": len(objects),
        "source_objects_checked": equal + len(distinct),
        "byte_identical": equal,
        "byte_different_with_equal_declarations": len(distinct),
        "declarations_checked_in_byte_different_objects": sum(count for _, count in distinct),
        "missing": missing,
        "scope": "Public .olean files. For byte-different objects, compare module and import fields, "
                 "declaration names, all ConstantInfo fields, types, theorem/definition/opaque bodies "
                 "and recursor rule expressions including binder names and annotations, plus extension "
                 "names and entry counts. Extension payloads are outside this comparison.",
    }
    tmp = args.output.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(record, indent=2) + "\n")
    tmp.replace(args.output)
    print(json.dumps(record))


if __name__ == "__main__":
    main()

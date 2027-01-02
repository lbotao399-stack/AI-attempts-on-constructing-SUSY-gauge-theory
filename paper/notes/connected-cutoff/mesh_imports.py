"""Narrow five Mathlib imports and remove one unused namespace for a scratch component replay.

Run only on the disposable project from formal/setup.sh. Never run this
on a working tree used for a formal receipt. The pinned original and
the narrower source are both accepted, with full-file SHA-256 checks.
"""
import argparse
from hashlib import sha256
from pathlib import Path


REPLACE = """import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.WLOG
"""


HEADERS = {
    "YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Beam/Docket.lean": (
        "0be6356fc627b53b74cff423afd1ec3b407f0791736628eaa7efb56f12f1afe3",
        "9f54478aaedfa81b68e1b4eb57d08dff04d2cb0c82babb35cfafa3bf320286b2",
    ),
    "YM/AnalyticBridge/RESET_INCOME_PORT/BulkFare.lean": (
        "5793f8d561c731e00837fa8475b65aeabc2e1f1e9ad8d947ba4ae6d2dd54f997",
        "0b5b8f045e4d61bcbb783973f426ccabe525114f6f1737876ecdf3e8fbecddf6",
    ),
    "YM/AnalyticBridge/SELECTED_ORDERED_KERNELS/Confirmed.lean": (
        "2a054d0cc2444e810059fb0a93a5e8579cea4338a01bf7d41ea1f15da8a0fb37",
        "3ac69a919a6341a469a2fa7c525c8eb8dc3ccdf5ba92a590cb35f617668a995b",
    ),
    "YM/AnalyticBridge/SELECTED_ORDERED_KERNELS/Currency.lean": (
        "9736d5e76f1852e1d237615cb256964ffea3927b3fcfb26557bfb9fca4408e34",
        "355ca6595a9b54e96687317f454fc4f842dbee950f9bd28a5b26f146cb494473",
    ),
    "YM/PhysicalNext/ORDERED_AFFINE_2B/Charts.lean": (
        "022ca9a1ad38a95c3ee84b34bc3bc00560cb0b946b21a3d109e8401fb177e15d",
        "748effeaf02006aeacceedd81fbd82e5f89e01932257ee0f9a7879c07e306542",
    ),
    "YM/UVNext/COUPLING_RESET/Root.lean": (
        "d0f7851e66527c73180f67b3abae631c915845bb7b39cc2b3b0d6e2a9b60b3d4",
        "2cb3de41ad4d916bf6dda46377dd708561b35745be42ec9026c6c6f7dafdf4d6",
    ),
}


def verify(project, apply=False):
    updates = {}
    for name, (original, narrowed) in HEADERS.items():
        path = project / name
        data = path.read_bytes()
        digest = sha256(data).hexdigest()
        if digest == narrowed:
            continue
        if digest != original:
            raise SystemExit(f"Unexpected input in {path}")
        replacement = REPLACE if name.endswith("/Root.lean") else ""
        if name.endswith("/Docket.lean"):
            result = data.replace(b"Blaze.March Captain Silica Height Brim",
                                  b"Blaze.March Captain Silica Brim", 1)
        elif data.startswith(b"import Mathlib\n"):
            result = data.replace(b"import Mathlib\n", replacement.encode(), 1)
        else:
            result = data.replace(b" import Mathlib\n", b"\n", 1)
        if sha256(result).hexdigest() != narrowed:
            raise SystemExit(f"Unexpected substitution in {path}")
        updates[path] = result
    if apply:
        for path, data in updates.items():
            path.write_bytes(data)
            print(f"Updated {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("project", type=Path)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    verify(args.project, args.apply)

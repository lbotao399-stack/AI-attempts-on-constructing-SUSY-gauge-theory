# Magnetic grid, two separated readings and the conditional sector gap

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root, proof and author checks.
Adjoint overlap after D08, D09 and F05. The first estimate sought
was a lower bound on the perturbed opposite block of the actual
finite magnetic trial problem. The fixed reference, the two charged
readings and the reduced determinant are treated together.
This is research toward U14–U17. No new grade or independent review
is claimed.

## Statements and dependencies

* [Reference](../overlap_magnetic_reference_dec28.md) and
  [GridPatch](GridPatch.lean) construct the reflected, row-evaluated
  Cayley links with the original P square and the $n^{-4}$ open
  product patch. P has periodic spin and the single magnetic
  obstruction in plane 12. The physical A measure remains the
  massless four-axis antiperiodic adjoint Majorana overlap.
* [Transfer](../overlap_magnetic_transfer_dec28.md) gives the
  analytic chart reconstruction and the occupied comparison
  under the indicated integration hypotheses.
  [SmoothTransfer](SmoothTransfer.lean) proves the three-color
  smooth estimate. [WordMoment](WordMoment.lean) and
  [TrialDelay](TrialDelay.lean) treat the Taylor test, the Gram
  matrices and both trial spaces using the original kernel.
* [Orbits](../overlap_magnetic_orbits_dec28.md) proves the finite
  complement estimate by two partial Fourier transforms and
  [a linear inverse](Resolvent.lean). [EightRead](EightRead.lean)
  gives a subspace of codimension at most eight with word lower
  bound $1/(2n)$ for every width and sufficiently large even $n$.
  [BandFloor](BandFloor.lean) proves both $1/(6n)$ bounds directly
  at the perturbed graph using [NinthDirection](NinthDirection.lean).
  The smooth transfer in the preceding item is optional.
* [Opposite](../overlap_magnetic_opposite_dec28.md),
  [SignalBound](SignalBound.lean) and [OppositeGap](OppositeGap.lean)
  remove the perturbed smooth reconstruction from the count.
  [GridChoice](GridChoice.lean) chooses $\epsilon>0$ and the
  frequency $K$ before the comparison constant. The choice of $n$
  covers the original powers of three times 32.
  [BandCount](BandCount.lean) and [NativePair](NativePair.lean) give
  the following conclusions for the graph projection $F$, with $E$
  the missing subspace in plus and $D_F=\Gamma(F-P_-)$.
  The block estimates combine by [Dirac decomposition](BothTrials.lean)
  and Transfer (1).

$$
 \begin{aligned}
 \operatorname{rank}_{\mathbb C}F &=6n^4-4,\qquad
       \ker D_F=E,\qquad \dim_{\mathbb C} E=4,\\
 \|(1-F)w\|&\ge\epsilon\|w\|/(96n)\quad(P_-w=w),\\
 \|D_Fu\|&\ge\epsilon\|u\|/(192n)\quad(u\perp E).
 \end{aligned}
$$

* [Pointwise](../overlap_magnetic_pointwise_dec28.md) derives
  the slot bounds for the original source replacement.
  [PointEstimate](PointEstimate.lean) checks its single-color
  Fourier estimate. This is a separate endpoint.
* [Scalar](../overlap_magnetic_scalar_dec28.md) uses two fixed
  profiles on P. [TrialCapture](TrialCapture.lean) and
  [CapturePair](CapturePair.lean) prove both compression floors
  $1/8$ and the ordered two-source coefficient $\ge1/32$.
  [OrderedReading](OrderedReading.lean) derives the sign and
  the lower bound $(c/n)^{6n^4-4}$ on the single determinant in
  the paired frames. [HaarVolume](HaarVolume.lean) proves a
  normalized Haar lower bound $1/(5832n^{12})$ for each link.
  Here $0<c\le\min(\epsilon/192,1/5832)$.
* [Saturation](Saturation.lean), [OrderedLimits](OrderedLimits.lean)
  and [NeutralValue](NeutralValue.lean) transfer the real part
  margin $1/64$ to the normalized scalar with the fixed period
  and the two original limits. [GridGap](GridGap.lean) supplies
  that scalar to the [operator implication](../OperatorTransfer/README.md).
  It proves $v^2=\xi>0$ for the real scalar expectation $v$ and
  derives a common $d>0$ with
  $P(d)w=\langle\Omega,w\rangle\Omega$, $HP(d)=0$, and
  $p=0$ or $p^0\ge0,\ (p^0)^2-\|\mathbf p\|^2\ge d^2$
  on the joint spectral support. Here $H$ is the sector Hamiltonian
  and $d$ a spectral threshold. The auxiliary period and the grid
  singular values give no numerical physical mass.

## Hypotheses still needed for a lattice theorem

1. [Band](BandData.lean) takes a Hermitian projection $H$ at
   $U$ and a stationary matrix with block relations, weighted
   absolute bounds and charge intertwining. It requires a single
   $B/n^2$ comparison of $D_H$ to the original ordered transported
   word at $U$. [MotionPrice](MotionPrice.lean) and the finite
   orbit calculation handle the unperturbed end. Deriving the
   sampled comparison and stationary data from the full interacting
   transformation remains open in this package.
2. [Terminal](Admission.lean) takes the side delay and the two
   numerical inequalities for weak and repair cutoffs. The
   corresponding estimates in the notes use the original choice
   of $x$ in [Pair](../../mass_gap_20261227/gap_twisted_pair_dec27.md).
   [Expansion](Saturation.lean) takes the ordered reading frames,
   a compensated stationary exponent and the exact undivided
   source identity with error at most $1/64$. That exponent includes
   the terminal gauge and stationary factors after compensation.
   Saturation takes integrability, the nonnegative slices, the
   equality with the original integral and the two vacuum bounds.
   The analytic slot replacement and the required interacting
   estimates of Pair are outside this Lean verification.
3. [Limits](OrderedLimits.lean) requires the cutoff limit at fixed
   period and then the selected period limit. The common smear,
   separated derivatives, rotating readings, periodic comparison,
   Ward equations and closed shells enter [Comparison](NeutralValue.lean).
   They are hypotheses on one common physical hierarchy.
4. The continuum domain, graph locality, cyclicity, normalized
   charge and stress data, spin and translation actions, scalar
   angular reading and compact tensor expansions in
   [gap_of_grid_fields](GridGap.lean) remain explicit. In particular
   graph locality is the stronger assumption described in
   [Operator transfer §1](../OperatorTransfer/README.md).
   No unconditional physical mass gap or low-window D01.2
   conclusion follows from the finite calculation.

## Reproduction

Use Python 3.12 or newer, Lean 4.19.0 commit `6caaee842e94`,
the full Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
including its umbrella, and the transitive Git objects pinned by
[verify.py](verify.py) and [the operator driver](../OperatorTransfer/verify_transfer.py).
The 158 imported magnetic and finite modules are read from
`4dc03cf969ff59c024ca8000c952c71bfa1c7ced`. [The manifest](PINNED_AUDIT.json)
records source and log digests. Use a fresh output path, from
the repository root.

~~~sh
set -eu
driver="$PWD/n1/research/overlap_adjoint_20261205/MagneticGrid/verify.py"
out=$(mktemp -d)
python3 -I -B -W error "$driver" "$out/sources" --sources-only
(
  cd n1/research/mass_gap_formal_20261227
  lake env python3 -I -B -c '
import os, sys
from pathlib import Path
here = Path(".lake/build/lib/lean").resolve()
os.environ["LEAN_PATH"] = os.pathsep.join(
    p for p in os.environ["LEAN_PATH"].split(os.pathsep)
    if p and Path(p).resolve() != here)
os.execv(sys.executable, [sys.executable, "-I", "-B", "-W", "error", "-u", *sys.argv[1:]])
' "$driver" "$out/native"
)
cat "$out/native/verified.json"
~~~

The default rebuilds the parent. To reuse a trusted local
[physical-fields replay](../../mass_gap_formal_20261227/PhysicalFields/REPLAY.md),
append `--fields /absolute/path/to/parent-output` to the driver call.
The pinned operator replay checks its local record and object hashes.
The provenance of a local cache must be established separately.

### Author replay on 28 December 2026 UTC

The sources-only run and the following verified build used the
same grid and operator inputs. The build reused a locally verified
690-module physical-fields parent (4,107 reports) with the
`--fields` option. It rebuilt the 126 operator modules (476 reports),
the 158 imported scientific modules (947 reports) and the 156 local
modules (791 reports) with `lean -j1 --trust=0`. Both joint imports
passed. The grid driver matched 1,738 axiom reports on 314 modules.
The only dependencies reported were drawn from `propext`,
`Classical.choice` and `Quot.sound`. The original
`XuGap.ActualMagneticSignedPaths.opposite_opposite` reported no axioms.

| SHA-256 record | Digest |
|---|---|
| Physical-fields audit | `ab7ffa1f91d370fc4f75d6caae9e666a30cebcdb4497203421fda6f71f49478b` |
| Operator audit | `226c32819addcb9c53fc28608dce8fde074033d836af1f83a5a677f3ea54c622` |
| Grid sources | `32a254f255f3493db602a9ed897acd2e70522deec3c124b886548299e576cce7` |
| Grid manifest | `5792a48a7c1323b188c0e0a0355481cd941644c873b1f5a73cb029e1cb2ec448` |
| Grid audit | `659345130e3548f8417a4a13b2aad382c16c860b2040ab5056fbe84c2feb5b83` |
| Joint source | `b5ef1e1b3fcbca22c9aeeb5ec8dcfc12d6a333050a61786c8573594bf282038a` |

The proof notes began at `bfb7a921d0057696512c8b93a2c8dcc48c003eb8`.
The first pre-integration check used `0ee5ee73fb4268c649f72200e4a9214694dfef8f`.
The orbit extension starts at `f396f0b7220aad33c30903bf38cfecee887af12f`.
The orbit extension was checked against `22826d7e8a21ec7a24a3ac4755a9849b8aafcbe9`.
The next finite estimate is the sampled comparison of
[Band](BandData.lean) for the native occupied projection.

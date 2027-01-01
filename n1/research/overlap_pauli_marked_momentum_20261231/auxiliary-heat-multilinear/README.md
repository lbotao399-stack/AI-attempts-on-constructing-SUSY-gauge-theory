# Actual fine-link grouped Wilson slack: ambient six-jet and exact read supplier

**Status:** independent research-only Lean packet for #1639 Paper Step18,
following Heat §2 and Rotation §2–3; no claim that Step18 has been closed.
The native source and independent review must distinguish real ambient
matrix directions, true nonlinear group-chart derivatives, and the
full rooted connected read/derivative moments. No remote mutation.

## Exact input and overlap check

Original main snapshot `28d86ad380e5737c909bd41e167a694dd5b613c1`.
Read-only fetch from the prior snapshot changed no worktree.
Original Heat blob `811a954fedcb13e86aaf8f6061994c41a71e7e8d`,
Rotation blob `9b74dea22bc3b6cf0aa8807c834afbf127780494`,
Lifts blob `fe1f110e8e3131c4253062172201c54d73afc2d4`.
Owner file pins `b7035a5e2169aeff0c66d78e148f1031c4b34e64`
and `80c3aceb7149061e117278363512257c700404e8`;
the named Step02/Functional/Wilson/Symmetry files are byte-identical in
both and in the local compiled source. Step01's proof body and actual
Pauli/adjoint definitions are exact: its existing cache port replaces
only the umbrella Mathlib import with a narrow Mathlib header (verified
by provenance.py). No new Mathlib module build. YM donor
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`, Lean4.32.0, Mathlib
`81a5d257c8e410db227a6665ed08f64fea08e997`.
Reuses locked/reviewed radial, arc, mark, boundary and regular heat
packets. Do not copy donor sources into a public packet.

Checked all five exact newly merged packet111 sources (see
`provenance.py` for SHA and original filenames):
- cae394: actual finite-read regular polynomial shells. These use
  regular full Wilson H and q-contraction at the regular reference,
  not unrestricted all-array radial replacement.
- 9fd17: local weak chart with arbitrary regular exterior.
- ceaa714: repeated labeled derivatives on held regular chart, math-only.
- 2bed55: mixed differences on simultaneous admitted regular endpoints.
- eed88: convergent contour resolvent in a small regular chart,
  rooted labeled cycles/open paths. The note explicitly does not
  differentiate across Borel selection.

Packet111's ActualHardTwoWilsonRows432.lean receipt covers real
offsite rows/AP sign with both directions, not all ambient fine
quartic or grouped radial mixed jets. The present packet therefore
formalizes the all-array fixed-k block supplier required by the old
Heat §2 before summing repeated groups; it does not reprove their
regular-only mathematical results or make a new competing chart.

## Mathematical result, module by module

* ActualRawColorBilinear: real polarization of the actual hard-two
  transporter `finePolar U V` and actual adjoint trace
  `colorPolar g h = tr(σ_a g σ_b h*)/2` (conjugation REAL linear).
  Fine sup-norm and fixed 3×3 coordinate assembly cost independent
  of lattice size N. Exact restriction `finePolar_exact`.
* ActualColorWilsonLinear: actual color hopping with true AP seam,
  donor jump and replica bounds, real-linear Wilson response
  with norm at most eight times the sup color-array norm; exact constant
  term 3Γ₅. No assumptions of invertibility or unitarity for the input
  color matrices.
* ActualFineHQuartic: actual raw fine H from same two-link product
  and same adjoint trace; equals owner's H on embedded SU2 fields.
  Its nonconstant part is a continuous four-linear diagonal,
  `fineHQuarticCLM_norm` ≤ quarticCost=8*colorCoordinateCost.
  The cost is fixed-dimensional; no compactness over a growing
  lattice. All embedded fine SU2 arrays have sup matrix norm ≤1.
* ActualFineHDerivativeBudget:
  `rawFineH_derivative_budget` for every positive m, all raw arrays:
  ||D^m H(U)|| ≤ (4)_m quarticCost ||U||^(4-m).
  In particular `actual_SU2_H_six_ambient` has m=1,2,3,4 upper
  bounds 4,12,24,24 times quarticCost; m=5,6 maps identically zero.
  The polynomial degree assertion is in **ambient** fine matrix
  coordinates, not a statement about nonlinear SU2 angle derivatives.
* ActualFineSlackDerivativeBudget: precise ordered noncommutative
  bilinear derivative estimate for products and constants. Actual
  rawFineSlack = 1−H²/256. For any k, all embedded fine SU2 base
  arrays (including irregular) all m=0,…,6 have bound
  (\|D^m T^k\|\le (64 C_T)^k)
  with fixed (C_H=13+24 C_4, C_T=1+64C_H^2/256).
  All derivatives above degree 8k vanish for any raw array.
  This crude bound is intentionally for **fixed k**; not itself the
  final geometric decay in n.
* ActualFineClippedDerivativeBudget: actual fixed 12×12 site
  matrix extraction (constant blockCoordinateCost), same slack
  power, actual radialTrunc from previous packet. At embedded SU2
  bases the unclipped block op norm ≤ blockCoordinateCost*2^k.
  Only within the single fixed 144-complex-coordinate matrix ball
  use smoothness+compactness to obtain M_k controlling every
  radial truncation derivative m≤6. This theorem's quantifier
  order is ∀k ∃M_k ∀N,cut,x,y,U,m; M_k is existential but no N
  dependence, no hidden regularity premise. Exact same clipped
  block on physical inputs. Faà di Bruno derivative estimate gives
  ||D^m clip(T^k) at U|| ≤ m! M_k D_k^m,
  D_k=1+blockCoordinateCost*finePowerCost(k).
  For the precise HS output multiply by 12 and the product of the
  actual ambient directional sup norms.
* ActualFineClippedReads: reuse donor Strict algebra, which itself
  does not require a Group on link values. Prove actual raw hopping
  and its adjoint Strict with range 1; actual raw H Strict with
  range1, actual slack^k Strict with range 2k. Thus on **arbitrary
  ambient arrays**, both exact two-link constituents in the previous
  complete fineReadSet determine the block; outside distance2k
  it is strictly zero. This is stronger than merely agreeing on
  SU2 (SU2 is not dense in the raw matrix space).
  Mask P_read of the actual finite read set is a real continuous
  linear map zero off-read, norm ≤1 on any ambient direction.
  `rawFineClippedBlock_jet_mask`:
  (D^m F(U)[V_1,\dots,V_m] =
    D^m F(U)[P V_1,\dots,P V_m]).
  Proof uses translated function G(W)=F(U+W) and equality G=G∘P,
  not an illicit derivative estimate at nonphysical base P U.
  `actual_clipped_read_direction_budget` gives actual uniformly
  bounded HS mixed jets for m≤6 times
  `∏ j, ‖fineReadMask x y k (V j)‖`.
  One direction entirely outside reads annihilates the whole
  derivative, including with repeated other labels. This is the
  exact local directional norm to which the original chart's
  polynomial direction weights can be bound.

## No false global-raw or chart claim

The prior radial packet's rawClippedBlock global value bound genuinely
holds at arbitrary ambient matrix arrays. However H≤13 and
replacedSlack weighted row/column q₁^n bounds are statements on all
**SU2 group arrays**, not on *all unbounded raw matrices*. Example
N=1, all four AP directions, every original coarse raw link=tI:
H=Γ(3+4t²). On the fine hard-two ambient array tI,
H=Γ(3+4t⁴), hence untruncated raw slack grows as degree8; r<k
ungrouped remainder is unbounded in t. This does not refute the
source's true group-array theorem. The exact fixed-k ambient jet
bounds above are at embedded SU2 base arrays; only their degree,
C∞ and raw read-support statements are globally unrestricted.
The example is rechecked symbolically. The literal physical turn
exp(i t σ₃) changes the adjoint coordinate as cos(2t),
with nonzero sixth angle derivative at zero. Never infer a sixth
group-chart derivative vanishing from quartic raw H.

Remaining to reach direct Heat §2: explicitly bind the original
normalized real chart/iterated left-turn derivatives and chart jet
direction weights (including quadratically growing directions);
transfer fixed local chart derivative caps to differentiated weighted
row/column block norms retaining the complete read lengths and
direction moments; prove the actual repeated-group product estimate
where ≤6 groups lose the undifferentiated geometric cap, remainder,
differentiated binomial/heat coefficient series and true scalar/mark
receivers. One still needs all other same-selected-law, physical
mass/family fit, original flags and repair, and Step18 OS positivity
suppliers. No global gap/regularity is assumed or inferred for
off-support extensions. No score or issue closure claim.

## Receipts

`./replay.sh` checks exact provenance and source manifest, rebuilds the
seven candidate modules in a fresh temporary import path from the
pinned existing cache with Lean --trust=0 -DwarningAsError=true -j1,
checks exactly 50 distinct standard-only audits, and reruns the
symbolic diagnostic. The script guards at 850000 KiB remaining.
The script's matrix tests use exact symbolic Gaussian-integer/rational
Pauli/gamma, actual N=1 AP and hard-two formulas, repeated derivatives
and periodic finite read geometry; no numerical proof of the analytic
smooth cutoff. Mutations include omission/reordering of actual
hard-two factors, wrong polynomial degrees, conjugate argument,
raw-domain bound and nonlinear-chart derivative confusion.
`SOURCE_SHA256SUMS` is the immutable source candidate; review separately.

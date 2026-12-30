# Independent native-Dot audit: actual discrete half-link plane geometry

Operator Renko6626. Independently assigned native Dot review, same-family
AI audit not cross-family scientific or human acceptance. Owner PR #1639
Step17/18 physical original-source effort, supporting Issue #1655.
No Codex, remote writes, original proof modification or score change.

## Verdict

**PASS, exact geometric subestimate only.** The Lean result is a real
discrete common offset lemma for the actual independent physical product
boxes with positive cell margins and ≤p occupied cells, including
overlaps/coincidences. It supplies the prescribed legal coarse grid
width and even cell counts in the original selected period geometry.
It does **not** prove the original physical uniform estimate, complete
the multicell grouped-word RP/chessboard argument, or supply the marked
summed-array RG estimates/vacuum lower bound. Pure geometric result;
no physics conclusion from this alone.

All six final package SHA entries, earlier manifests/dependency pins and
prior exact Fourier rebound hashes matched. The single source module
recompiled afresh into isolated replay-oleans with prior independent
replay imports and actual owner Lean 4.32.0/Mathlib
81a5d257c8e410db227a6665ed08f64fea08e997. All **7** named public
declarations from exact Audit.lean matched independent audit output,
standard-only (propext, Classical.choice, Quot.sound), zero sorryAx or
additional axiom. See independent-replay.log, axiom-replay.log,
dependency-verification.log and reviewed-source-sha256.txt. Final proof
bytes 6cdb923ee5a3d2df18215ce2714fa9793d825afbf53f6372afa41fddbeb71db1.
Owner actual Target imported 3eae9ed00cd7d846fecfd394bc818743f6308a6a
(previously verified latest docstring-only change 967fa99dc...).

## Primary sources and donor distinction

Pinned main 81802336ff39a567901c59a19f42c37f84209a6f, read actual
Limits 6cb1cb6755310124994ad9b99596bf95b2c66336 §§3–5 and actual Common
schedule c07cdcd69795530093b3566ba10ce8640ca61923. Limits §3:
period d=3^i, cell side ℓ=3^k/2^q, 1≤q≤5, k≤i, even M=d/ℓ;
link faces at offsets (nμ+1/2)a0 with 1/a0=32 times a power of 3;
groups of arbitrary physical coincidences within group, δ0 positive
face margin and distance at least 2δ0 between groups. In auxiliary
observation case additional margins B_s a_s apply. §5 is *pure physical
fields*, original scalar subtractions, one group per occupied cell, no
separation requirement within that group. It allows enlarging ℓ to meet
fixed margin/scale requirements; this packet uses q=1 and a somewhat
coarser sufficient bound on ℓ, permissible. It neither constructs
observation margins nor alters bare trajectory or normalization.
The eventual fixed-word period fitting, AP spin transport and finite
physical source laws remain separate previously tracked suppliers.

Exact prior Board/Planes.lean blob
3c3e95dbd83be826ae7cd882d648026c75ac5061 inspected.
Board.planes proof actually uses the discrete sample family internally
but its **theorem conclusion** only returns real y in an interval
with the distance property, not an indexed candidate identity needed
for literal half-link planes. Board.planes4 likewise real-vector
output, Board.in_cell uses floor after centering. The new finite Fin
indexed pigeonhole proof is an appropriate minimal strengthening for
actual half-link geometry, reuses the proof idea without asserting the
4.19 Board DAG available in owner 4.32. Crucially Board.val_le_size
explicitly requires ManyFields, Ordered, and same-cell pairwise
BoundsSplit.Sep; its old marked/time-ordered carrier differs. These
cannot be deduced from the new box fit for overlapping or coincident
physical fields. New theorem has no such premises and returns only
geometry. No reuse of Board.val_le or its analytic estimates claimed.

## Mathematical audit

- Generic discrete_plane_avoidance: with d>0 and (p+1)d≤ℓ, candidates
  base+j d for j∈Fin(p+1) have circular gaps at least d, including
  last-to-first around ℓ. Negation of desired nonstrict distance
  ≥d/2 produces for each candidate i(j)∈Fin p and integer t_j a
  **strict** bad distance <d/2. Pigeonhole on Fin gives two distinct
  candidates spoiled by the same centre. If t equal, distinct
  integer j gap at least1, contradiction of strict less-than-d
  sum of distances. If t differ, |t−t'|≥1 and |j−j'|≤p;
  ℓ−p d≥d even at exact boundary, contradiction.
  Trichotomy proof and nonnegative bounds correctly cover negative
  centres and integer shifts of arbitrary magnitude. p=0 vacuously
  gives one available candidate. Equality at d/2 is allowed and
  matters for exactly saturated margins.
- linkOffset a0 J j is exact (jJ+1/2)a0. hJ≥2(8+δ)>0 (δ>0)
  ensures J>0, d=J a0>0. Thus offset≥0 and ≤p J a0+a0/2
  <(p+1)J a0≤ℓ: representative interval **[0,ℓ)**, not closed at
  ℓ or approximate continuous phase. Generic avoidance with
  base=a0/2 gives centre distance≥J a0/2≥8+δ for **every**
  integer translate of a plane. No floor rounding of candidate
  may ruin margin; candidate inherently half-integer multiple.
- support_in_buffered_cell takes n=floor((c−y)/ℓ), not truncation,
  and uses both nearest planes indexed n,n+1. The centre is at
  least 8+δ from them; subtract/add 8 to get whole radius8 closed
  coordinate interval inside [y+ℓ n+δ, y+ℓ(n+1)−δ]. This explicitly
  preserves positive distance δ for every profile support point,
  includes endpoints/boundaries and negative cell indices. The
  theorem's δ>0 included, not inferred from separation.
- actual_boxes_legal_grid calls each independent physical coordinate
  with all p centre components on that coordinate. Chooses one
  four-vector common offset, not one offset per word and not one
  scalar simultaneously shared across all axes. The same coordinate
  cell index for every point of one position's actual tsupport
  gives one buffered cell per position; image under Finset.univ
  cardinal ≤ p. No pairwise exclusion of tests, positions or
  labels. Coincident centres receive same floor cell on every axis;
  overlapping supports not forced into different groups. Different
  lifted cells have face buffers giving ≥2δ along at least one axis.
  Occupied cell count on lifted cover; no assertion all different
  integer indices remain different mod finite M before adequate
  period size. Empty profiles or p=0 safe.
- actual_grid_size_exists uses actual a0=(32·3^s)^-1. Choose J integer
  ≥2(8+δ)/a0 using exists_nat_ge, no truncation below threshold;
  choose k so 3^k>2·max((p+1)J a0,4δ+1) by unbounded positive
  powers. Bound guarantees d positive, ℓ≥(p+1)d and ℓ>4δ
  independently of all translated positions. ℓ=3^k/2 has exact
  integer ratio ℓ/a0=16·3^(k+s). Thus each plane at
  y=(jJ+1/2)a0 plus t ℓ is coarse half-link; with the original
  odd refinement schedule it is also half-link at those finer
  scales (that latter assertion depends on the actual odd
  spacings source, not a generic claim for any schedule).
  For i≥k, M=2·3^(i−k) natural even and exact Mℓ=3^i. All required
  existential choices before centre data. No selected-period or
  depth-dependent profile scaling. Cell size may be enlarged
  further for source thresholds, but proof does not implement
  those analytic thresholds.

## Study limit and the first physical wall

This geometry allows the group's hypotheses of Limits §5 to be
*arranged* at sufficiently large actual periods. It does not prove
those hypotheses, and cannot replace (6)/(7)/(8). The source of
the required uniformity is the genuine normalized filled coefficient
(6) independent of d,N and number of cells (onset may depend on d
as fixed before cutoff), followed by true grouped repeated-cell
RP/chessboard (4 axes, even cells), returning product bound (8)
of the same normalized original functional. The donor's separated
in-cell hypotheses are a distinct weaker problem. No assumptions
of independent physical gauge law or normalized copies hidden here.
Author's explicit remaining task of complete marked rooted summed-array
cost, full groupwise multilinear occurrence product, physical
flag/path roster/joint history integration, same vacuum lower, and
period/depth uniformity is consistent with actual Limits §§3–5 and
the cited Connected and Products structure. A finite counting lemma
or isolated column norm is not by itself complete normalized
physical-source inequality, and this review does not certify those
other unfinished analytic claims. Old physical UniformTranslatedProductBound
remains a source supplier; the corrected-source receiver earlier
proved how to transfer it if established.

## Independent exact regression

`check_link_plane_geometry.py` uses Fraction arithmetic, exhaustive
small p and independent randomized larger p, exact modulo distance,
negative planes, strict spoiler-bound count, exact endpoint equality,
floor/margin, independent-axis offsets and schedule arithmetic
over multiple a0 and δ including very small and large, repeated and
overlapping centre arrays. Odd-refinement half-link arithmetic is
a finite source consistency check, not a new Lean claim about
arbitrary refinement. Explicit mutant discriminators cover p instead
of p+1, excluding exactly saturated margins, missing wrap spacing,
missing half-link shift, checking only centre instead of full box,
negative truncation, using same scalar across axes, insisting on
distinct cells for coincident centres, odd cell counts and even
refinement. See exact-regression.log for counts. Finite tests supplement
the Lean proof; do not infer physical analytic bounds.

Exact final regression results: 12,960 generic candidate lists,
39,258 single-centre strict spoiler counts, 855,316 signed integer
plane checks, 120 schedules, 480 even-period counts, 3,360 legal
axis offsets, 53,760 odd-refinement link identities, and 120,400
closed support margin samples. Ten explicit mutation/scope checks
passed. No counterexample to the claimed geometric lemma found.

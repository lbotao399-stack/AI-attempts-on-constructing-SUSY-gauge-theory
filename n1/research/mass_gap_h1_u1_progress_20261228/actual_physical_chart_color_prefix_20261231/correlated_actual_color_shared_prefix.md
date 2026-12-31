# Actual finite owner instruction color, shared prefix and one-soft identity

Physical pins original 4f09814d Repair §1 (overlap_occupied_repair_dec24.md, blob675aca93…), Integrand §§2–3 (blob2d7533f6…), OrderVacuum §3 (blob1ef6735…), Common §3 (blob original same). Original instructions derive from (118.3)/(118.4): one correlated instruction field per reference lattice, independent Haar site frames separate; complete finite cyclic insertion law per displacement coset cycle, independent ONLY across different cycles/displacements and separate auxiliary scaled-site marks. No uniform independent coloring on individual lattice sites. Repair §1 explicitly says same variables in overlapping windows, complete determination/independence halo before joining; disjoint enlarged support permits joint restrictions factorization, not independent physical action-weighted links. Integrand §2 separate continuous priorities not summed over permutations. Vacuum §3 original eligible tree/root/coordinate record is sampled once at the physical site, shared by all incident bonds and all occurrences; reversed bond uses inverse. Thus tree tags, correlated four-color instruction, auxiliary group tags and Haar site frame are distinct. No universal 4^L count for ALL tags.

## 1. Actual color count and weight, not uniform probability

Compiled b1-native432/OriginalActualRepairColorWord851 defines Color=Fin4, B recursively sums positional deletion words for proper open words with B(empty)=1; C cyclic proper recurrence, length2 proper weight2. Same equal deleted words retain multiplicity by positional list. OriginalActualRepairColorNormalized851 defines Words q=Fin q→Color, Zopen=sum B, Zcyc=sum C, openLaw=B/Zopen, cycLaw=C/Zcyc. Exact cardinal of Words q is 4^q (Fintype.card_fun; q true cycle length, NOT blocking ratio L). Includes all zero-weight improper words, no divide by 4^q. For q≥2, Zcyc>0 and actualCyclicMassPositivePeriod from compiled OriginalActualRepairDisplacementColorLaw851 yields ∑ cycLaw=1. Exact q=2 has twelve proper ordered words each weight1/12, four equal-color pairs zero; immediate counterexample to two independent uniform colors.

Compiled OriginalActualRepairInstructionLaw851:
Tag array A=(DisplacementFields (n:=n) R × ScaledMarks n G); instructionLaw R A=allDisplacementLaw R A.1 * scaledMarkLaw n A.2. Here allDisplacementLaw product over actual nonzero bounded physical displacements, then actual coset cycles, each cycLaw at actual cycle period. Positivity/proper along actual physical shift follows physicalLiftProper. scaledMarkLaw independent true sites on 384*n scaled torus with each uniform actual finite G. PhysicalSignedTagGroup in compiled OriginalActualRepairSignedTagGroup851 is axisSymmetryGroup×Multiplicative(ZMod2), the signed permutation group commuting oppositeAxis, with separate charge bit, cardinal 2^4·4!·2=768; not 4 colors. Actual instructionMass R hn with hn:2R<n, Nonempty G gives complete probability1. Count of full A is product of 4^q over actual cycles times |G|^{(384n)^4}, not a per-owner independent approximation. No need evaluate whole huge cardinal.

## 2. Exact shared prefix/owner law with one normalized soft draw

At fixed complete held physical R_f,V and actual whole instruction draw a, all already accumulated coefficient H(a,R_f,V) is held, including untouched prefix/selector, owner colors and full source ordering. The same actual forward predictor Q(a,R_f,V) feeds one soft kernel k_y(Q,W), normalized by compiled literal ownerGaugeKernelUnit. Pointwise
∫ H(a,R_f,V) k_y(Q(a,R_f,V),W)dW = H(a,R_f,V).
Multiply by original actual instructionLaw(a) and sum once. Thus exact identity for arbitrary H(a,R_f,V), not just a-independent F, retains all shared prefix weights. If prefix event P(a)=p, put its **one** indicator inside H. Result is exactly unnormalized original joint restriction, no denominator at prefix, no resampling of the overlapping tags. For raw literal physical signed word F(R_f,V) independent of all auxiliary instructions, H=fiberIntegrand ×1 and actual instructionMass gives original physical hardTwoIntegral as prior OneSoft; full signed denominator unchanged. If H already tag-dependent, mass1 DOES NOT remove tag from H. Only sum the genuine jointly weighted array, preserving overlap; no use of original partition on an altered prefix.

Exact source candidate smallest additional leaf:
```lean
import ActualLiteralPaperSoftKernel432
import OriginalActualRepairInstructionLaw851
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.BigOperators
noncomputable section
namespace Step17Source.Occupied.Reindex.HeldHaar
open MeasureTheory Complex
open XuGap.ActualRepairColorWord851 XuGap.ActualRepairInstructionOrbit851
open scoped BigOperators
variable {n : ℕ} [NeZero n]
variable {G : Type} [Fintype G] [Nonempty G]
local instance : NeZero (384*n) := ⟨by have h := NeZero.ne n; omega⟩

/-- Literal finite four-color CYCLIC word law and an arbitrary
    complete prior held coefficient. All words, including zero
    weights; same word on both sides. -/
theorem actualCyclicOwnerSoft (q : ℕ) (M : ℕ+) (y : ℝ) (hy : 0≤y)
    (H : Words q→ℂ) (Q : Words q→Paper.GaugeField M) :
    (∑ a : Words q, (cycLaw q a:ℂ) *
      (∫ W : Paper.GaugeField M,
        H a*(ownerRosterDensity y (Q a) W:ℂ) ∂Paper.gaugeMeasure M)) =
      ∑ a : Words q,(cycLaw q a:ℂ)*H a := by
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,integral_complex_ofReal,
    ownerGaugeKernelUnit M y hy,Complex.ofReal_one,mul_one]

/-- Complete actual instruction bank, no independence across
    overlapping owner references or individual site colors. -/
theorem actualInstructionOwnerSoft (R : ℕ) (M : ℕ+) (y : ℝ) (hy : 0≤y)
    (H : DisplacementFields (n:=n) R×ScaledMarks n G→ℂ)
    (Q : DisplacementFields (n:=n) R×ScaledMarks n G→Paper.GaugeField M) :
    (∑ a : DisplacementFields (n:=n) R×ScaledMarks n G,
      (instructionLaw R a:ℂ) *
        (∫ W : Paper.GaugeField M,
          H a*(ownerRosterDensity y (Q a) W:ℂ) ∂Paper.gaugeMeasure M)) =
      ∑ a : DisplacementFields (n:=n) R×ScaledMarks n G,
        (instructionLaw R a:ℂ)*H a := by
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_const_mul,integral_complex_ofReal,
    ownerGaugeKernelUnit M y hy,Complex.ofReal_one,mul_one]

theorem actualInstructionOwnerSoft_vacuum (R : ℕ) (hn : 2*R<n)
    (M : ℕ+) (y : ℝ) (hy : 0≤y) (D : ℂ)
    (Q : DisplacementFields (n:=n) R×ScaledMarks n G→Paper.GaugeField M) :
    (∑ a : DisplacementFields (n:=n) R×ScaledMarks n G,
      (instructionLaw R a:ℂ) *
        (∫ W : Paper.GaugeField M,
          D*(ownerRosterDensity y (Q a) W:ℂ) ∂Paper.gaugeMeasure M)) = D := by
  rw [actualInstructionOwnerSoft R M y hy (fun _=>D) Q,
      ←Finset.sum_mul,←Complex.ofReal_sum,instructionMass R hn,
      Complex.ofReal_one,one_mul]
end Step17Source.Occupied.Reindex.HeldHaar
```
Pointwise H arbitrary includes a literal prefix indicator times the full coefficient at exact held R_f,V. Use prior ActualLiteralPaperOneSoft432 actualOneSoftTargetExpectation with Tag=A and w=instructionLaw, q actual predictor, hw by instructionMass. A distinct independently drawn second reference lattice instruction can be summed by sequential application while holding first; source original Repair explicitly independently draws ONE per lattice. Other conditional tree/record tags with normalized law can be inserted by same nested argument without resampling already read ones.

## 3. Actual overlap and grouped marginal (not an independent soft tag assumption)

On one actual cycle, if only position0 is missing and all other observed x are fixed, exact compiled cycLawGapOpen gives
∑_{b∈Fin4} cycLaw (q+1) (Fin.cons b x) = openLaw q x (q>0).
With actual H that reads b, leave inside the sum; only when H depends solely on x can pull H out. Further normalized openLawGapIndependent splits a true missing middle position: ∑b openLaw(m+n+1)(x,b,z)=openLaw(m)x openLaw(n)z. Repeated actual rotated cyclic deletion and open-word cuts give joint law of observed consecutive runs, using ActualOccupiedInstructionPieceMarginalReceipts432. If prefix and new component share any color, retain the same coordinate, join supports, no new sum over that color. If neighboring observed positions are on the same cycle with no gap, still one contiguous run, cannot factor. If an entire cycle is observed, leave whole joint law in the one actual owner.

Exact physical owner allocation in ActualOccupiedInstructionComponentSeparation432: actualInstructionReadHalo includes determination+independence support in each source lattice before projection; actualInstructionDistinctComponentSeparated shows shared/near coordinates force actual projected decorated graph connectivity; actualInstructionNoCrossAdjacent makes different components impossible adjacent observed cycle positions when displacement bounded by halo. Then ActualOccupiedInstructionPieceMarginalReceipts432 and ActualOccupiedInstructionAllCycleProduct432 assemble true marginal receipts; ActualOccupiedDoubleInstructionIntegration432 two distinct reference lattice fields. These newer source files not asserted compiled. Existing compiled finite cyclic deletion/normalization and full instruction probability supply exact smallest client above; full marked owner reentry still requires actual physical read roster and admitted graph. No score/T12/B08 closure.

## 4. Author physical hcos, hsinc and hasin rebind

ActualFrameExpScalarAndChord432 exact actualFrameCosSquareEval(r) and actualFrameSincSquareEval(r,hr≠0), actualFrameSincZero have exactly the types of hcos, hsinc, hsinc0 in ActualCompatibleSmoothClip432.actualSmoothClipMatrix_eq; no new field or scale. Proof by actual entire series and Real.cos_eq_tsum, Real.sin_eq_tsum; mathematical formula true. Author-t12 ActualClipAsinPhysicalRebind432 actualClipAsinFactor_angle: chord^2=2−2Re(u00), cap Re>1/2 implies chord<2; anglePositive from actual chord>0, angleLtPi; if angle≥π/2 then cos nonpositive using exact pinned theorem Real.cos_nonpos_of_pi_div_two_le_of_le (hx1:π/2≤angle)(hx2:angle≤π+π/2) contradict Re>1/2. In this actual cap norm square=sin² angle, FTC scalar identity gives ratio. Parent can rebind all remaining premises trivially to exact physical series eval statements if importing their compiled source, not yet a native verdict. No assertion about contour derivative on hard clipping boundary.

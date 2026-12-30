import WilsonPatch.BareEquality
import XuGap.ProjectorTrace

/-!
# Index and complementary gap of the literal fine Wilson overlap
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}
variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}
open XuGap.ActualFiniteSU2OverlapU01 (charge pfaffianOrdered orderedMatrix slotCount polarity slack)
open scoped Matrix.L2OpNorm
variable {β : ℝ} {p : PatchChoice}

omit [NeZero n] in
theorem field_trace (F : Op n) (h : F*F = F) :
    F.trace = (finrank ℂ (occupied F):ℂ) := by
  have e : (occupied F).map (flatten n).toLinearMap = LinearMap.range F.mulVecLin := by
    apply le_antisymm
    · rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨flatten n v,rfl⟩
    · rintro _ ⟨v,rfl⟩
      exact ⟨_,⟨(flatten n).symm v,rfl⟩,rfl⟩
  rw [OriginalMeasure.trace_projection _ h,←e,LinearEquiv.finrank_map_eq]

theorem periodic_trace (h : twistedGauge β A ≠ 0) :
    ((1:ℂ)/2) * (12*(n:ℂ)^4 + (polarity (fineKernel (seam A) 1)).trace) =
      (finrank ℂ (periodicSpace A):ℂ) := by
  have e : Fintype.card (Slot n) = 12*n^4 := by
    simp [Slot,Site]
    ring
  rw [periodicSpace,←field_trace _ (fine_projection h).sq,fineOccupied,
    Matrix.trace_smul,Matrix.trace_add,Matrix.trace_one,smul_eq_mul,e]
  push_cast
  rfl

theorem index_four (h : twistedGauge β A ≠ 0) (r : finrank ℂ (periodicSpace A) + 4 = 6*n^4) :
    (polarity (fineKernel (seam A) 1)).trace = -8 := by
  have a : (finrank ℂ (periodicSpace A):ℂ) + 4 = 6*(n:ℂ)^4 := by exact_mod_cast r
  rw [←periodic_trace h] at a
  linear_combination 2 * a

theorem dirac_eq (A : Config n) :
    bandDirac (fineOccupied (seam A) 1) = onFields (magneticOverlap A) :=
  LinearMap.ext (physical_dirac A)

def zeroSpace (A : Config n) := LinearMap.ker (onFields (magneticOverlap A))

structure Index (p : PatchChoice) (A : Config n) : Prop where
  slack_bound : ‖slack (fineKernel (seam A) 1)‖ ≤ 1023/1024
  trace : (polarity (fineKernel (seam A) 1)).trace = -8
  rank : finrank ℂ (periodicSpace A) + 4 = 6*n^4
  chiral : zeroSpace A = (periodicSpace A)ᗮ ⊓ physicalPlus n
  four : finrank ℂ (zeroSpace A) = 4
  opposite : ∀ w ∈ (physicalPlus n)ᗮ,
    p.s.ε/(96*n) * ‖w‖ ≤ ‖onFields (magneticOverlap A) w‖
  reduced : ∀ u ∈ (zeroSpace A)ᗮ, p.s.ε/(192*n) * ‖u‖ ≤ ‖onFields (magneticOverlap A) u‖
  local_zero : ∀ u ∈ zeroSpace A, ∀ x : Site n,
    ‖u x‖ ≤ pointCost p.D*(2*(fineCost*p.D)+1)*(n:ℝ)⁻¹^2*‖u‖
  local_inverse : ∀ u ∈ (zeroSpace A)ᗮ, ∀ x : Site n,
    ‖u x‖ ≤ complementCost p.D p.s*‖onFields (magneticOverlap A) u‖
  frame : measuredPair (zeroSpace A) physicalJ (3^p.j)
  probes : ∀ u ∈ zeroSpace A, ∀ r : ℝ,
    ‖u‖^2/8 ≤ weight (gridProbe n r (3^p.j)) (asSite u)

theorem fine_index (h : twistedGauge β A ≠ 0)
    (g : ready p.s (fineCost*p.D) n (3^p.j))
    (q : A ∈ patch (reference p.s.ε n) ((n:ℝ)⁻¹^4)) :
    Index p A := by
  let t := p.loops n A q
  let d := fineBand h p.p.le t
  have eq : d.F = fineOccupied (seam A) 1 := fine_graph h p.p.le t
  obtain ⟨_,r,a,_,_,_,pair,_⟩ := native_pair p.s g d q
  obtain ⟨ker,low,opp⟩ := dirac_estimates p.s g d q
  have e : bandDirac d.F = onFields (magneticOverlap A) := by rw [eq,dirac_eq]
  have z : zeroSpace A = missing d.F := by rw [zeroSpace,←e,ker]
  rw [eq] at r
  refine ⟨(fine_wilson_bounds h).1,index_four h r,r,by rw [z,eq];rfl,
    by rw [z];exact a,?_,?_,?_,?_,by rw [z];exact pair,?_⟩
  · intro w hw
    rw [←e,band_minus _ w hw]
    exact opp _ hw
  · rw [z,←e]
    exact low
  · rw [z]
    exact point_missing (size_eight g) p.p.le t d
  · rw [z,←e]
    exact point_complement (size_eight g) p.p.le t g d q
  · rw [z]
    exact (band_estimates p.s g d q).2.1

#print axioms XuGap.MagneticGrid.WilsonPatch.field_trace
#print axioms XuGap.MagneticGrid.WilsonPatch.periodic_trace
#print axioms XuGap.MagneticGrid.WilsonPatch.index_four
#print axioms XuGap.MagneticGrid.WilsonPatch.dirac_eq
#print axioms XuGap.MagneticGrid.WilsonPatch.zeroSpace
#print axioms XuGap.MagneticGrid.WilsonPatch.Index
#print axioms XuGap.MagneticGrid.WilsonPatch.fine_index

end XuGap.MagneticGrid.WilsonPatch

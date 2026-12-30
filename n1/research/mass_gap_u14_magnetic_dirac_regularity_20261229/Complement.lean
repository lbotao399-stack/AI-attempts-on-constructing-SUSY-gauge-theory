import Regularity.CoreRange

/-!
# A bounded partial inverse on the smooth range of the original Dirac operator
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory

open XuGap.ActualMagneticGraphBound XuGap.ActualMagneticGraphClosure
open XuGap.NativePTransitions947 (Vec)
open XuGap.NativeGridCells947 (unitMeasure)
open Submodule
variable {s : Selection} {X Y U V : CellSpace} {u v : Vec → Fiber}


theorem distribution.skew_test (h : distribution s X Y) (a : U ∈ smoothDomain)
    (b : distribution s U V) : ⟪X,V⟫_ℂ + ⟪Y,U⟫_ℂ = 0 := by
  obtain ⟨v,p,rfl⟩ := a
  rw [←(distribution_of_test s p).single b]
  exact h v p

theorem distribution.perp (h : distribution s X Y) : Y ∈ (continuumSpace s)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro U t
  have g := h.skew_test (core_representative t) (distribution_zero.mpr t)
  simpa only [inner_zero_right,zero_add] using g

theorem reduced_perp (s : Selection) (X : CellSpace) :
    X-limitingProjection s X ∈ (continuumSpace s)ᗮ := by
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro Y t
  rw [inner_sub_left,limit_inner,fixed_iff.mp t,sub_self]

theorem projected_kernel (s : Selection) (X : CellSpace) :
    limitingProjection s X ∈ continuumSpace s :=
  fixed_iff.mpr (limit_fixed s X)

theorem smooth_preimage (h : Y ∈ smoothImage s) :
    ∃ X ∈ smoothDomain, X ∈ (continuumSpace s)ᗮ ∧ distribution s X Y := by
  obtain ⟨U,p,b⟩ := h
  have q := projected_kernel s U
  refine ⟨_,smoothDomain.sub_mem p (core_representative q),reduced_perp s U,?_⟩
  simpa only [sub_zero] using b.sub (distribution_zero.mpr q)

theorem original_section (p : Test u) :
    physicalField p.twice.continuous = cellOf p := by
  apply Lp.ext
  filter_upwards [field_eval p.twice.continuous,cell_eq p] with x a b
  exact a.trans b.symm

theorem smooth_estimate (h : X ∈ smoothDomain) (b : X ∈ (continuumSpace s)ᗮ)
    (a : distribution s X Y) : s.ε/96 * ‖X‖ ≤ ‖Y‖ := by
  obtain ⟨v,p,rfl⟩ := h
  rw [←(distribution_of_test s p).single a,←original_section p,←original_field s.ε p]
  rw [←original_section p] at b
  exact continuum_complement s p.twice p.seam b

#print axioms XuGap.MagneticGrid.Regularity.distribution.skew_test
#print axioms XuGap.MagneticGrid.Regularity.distribution.perp
#print axioms XuGap.MagneticGrid.Regularity.reduced_perp
#print axioms XuGap.MagneticGrid.Regularity.projected_kernel
#print axioms XuGap.MagneticGrid.Regularity.smooth_preimage
#print axioms XuGap.MagneticGrid.Regularity.original_section
#print axioms XuGap.MagneticGrid.Regularity.smooth_estimate

end XuGap.MagneticGrid.Regularity

import TexLimit

/-!
# Subtract the vacuum component while keeping the full invariant projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace HeatLimit

open SectorMoments
variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem centered {z : T.H} (h : Fields T) (p : Projects T.U v z) (a : ℂ) :
    (proj T (v - a • (T.Ω : T.H)) : T.H) = z - a • (T.Ω : T.H) := by
  have b : Fixed T (z - a • (T.Ω : T.H)) := by
    intro x; rw [map_sub,map_smul,p.1,h.vacuum_trans]
  apply MixedVacuum.fixed_eq (fixed_proj _) b
  intro u hu
  rw [test_proj hu,inner_sub_right,inner_sub_right,p.2 u hu]

theorem subtract_line {z : T.H} (h : Fields T) (p : Projects T.U v z) :
    ‖z - ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H)‖ ^ 2 =
      ‖z‖ ^ 2 - ‖⟪(T.Ω : T.H),v⟫_ℂ‖ ^ 2 := by
  let c := ⟪(T.Ω : T.H),v⟫_ℂ
  let a := (T.Ω : T.H)
  have l : ‖a‖ = 1 := h.vacuum_norm
  have j : ⟪a,a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,l]; simp
  have e : ⟪a,z⟫_ℂ = c := p.2 a h.vacuum_trans
  have r : ⟪c • a,z - c • a⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_sub_right,inner_smul_right,e,j,mul_one,sub_self,mul_zero]
  have g := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ r
  rw [add_sub_cancel,norm_smul,l,mul_one] at g
  change ‖z - c • a‖ ^ 2 = ‖z‖ ^ 2 - ‖c‖ ^ 2
  simp only [sq]
  rw [g,add_sub_cancel_left]

theorem centered_square (h : Fields T) (sp : T.U.SpectrumIn forwardCone)
    (d : Decomposes D) (u : Approx D v w) {z : T.H} (p : Projects T.U v z) :
    (∫ x, ‖amplitude D w x - ⟪(T.Ω : T.H),v⟫_ℂ‖ ^ 2 ∂D.μ) =
      ‖z‖ ^ 2 - ‖⟪(T.Ω : T.H),v⟫_ℂ‖ ^ 2 := by
  have e := (projected_approx h sp d (remove_mean u ⟪(T.Ω : T.H),v⟫_ℂ)).2
  rw [centered h p,subtract_line h p] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [good_fields d] with x hx
  have j : ⟪((D.F x).Ω : (D.F x).H),((D.F x).Ω : (D.F x).H)⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K,hx.vacuum_norm]; simp
  simp only [amplitude,inner_sub_right,inner_smul_right,j,mul_one]

#print axioms HeatLimit.centered
#print axioms HeatLimit.subtract_line
#print axioms HeatLimit.centered_square
end HeatLimit

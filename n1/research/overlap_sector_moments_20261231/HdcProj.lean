import HgmEnd

/-!
# Subtract the squared two-point reading from the damped four-point norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {m : ℕ}

theorem smear_vac (b : Fields T) {f : Test} (a : UnitMass f) :
    Band.smear T.U f (T.Ω : T.H) = (T.Ω : T.H) := by
  rw [Band.smear_apply]
  simp only [b.vacuum_trans,integral_smul_const]
  unfold UnitMass at a
  rw [a,one_smul]

theorem subtract_square (b : Fields T) (v : T.H) {f : Test} (a : UnitMass f) :
    ‖Band.smear T.U f (v - ⟪(T.Ω : T.H),v⟫_ℂ • (T.Ω : T.H))‖ ^ 2 =
      ‖Band.smear T.U f v‖ ^ 2 - ‖⟪(T.Ω : T.H),v⟫_ℂ‖ ^ 2 := by
  let c := ⟪(T.Ω : T.H),v⟫_ℂ
  let w := (T.Ω : T.H)
  let y := Band.smear T.U f v
  have l : ‖w‖ = 1 := b.vacuum_norm
  have j : ⟪w,w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K,l];simp
  have u : ⟪w,y⟫_ℂ = c := same_mean b v a
  have p : ⟪c • w,y - c • w⟫_ℂ = 0 := by
    rw [inner_smul_left,inner_sub_right,inner_smul_right,u,j,mul_one,sub_self,mul_zero]
  have r := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ p
  rw [add_sub_cancel,norm_smul,l,mul_one] at r
  rw [map_sub,map_smul,smear_vac b a]
  change ‖y - c • w‖ ^ 2 = ‖y‖ ^ 2 - ‖c‖ ^ 2
  simp only [sq]
  rw [r,add_sub_cancel_left]

theorem four_two (b : Fields T) (h : Fin m → Test) (W V : T.L) (f : Test) (a : UnitMass f) :
    varianceBound T h W V f =
      ‖Band.smear T.U f (productVector (whole T) h W V)‖ ^ 2 - ‖gram (whole T) h W V‖ ^ 2 := by
  unfold varianceBound
  rw [gram_eq (F := whole T) b,subtract_square b _ a]

#print axioms SectorMoments.smear_vac
#print axioms SectorMoments.subtract_square
#print axioms SectorMoments.four_two
end SectorMoments

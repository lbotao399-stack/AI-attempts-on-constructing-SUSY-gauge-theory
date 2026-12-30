import VaJacobian
import VaNormalize
import VaRules

/-!
# Transport the two invariant arguments without assuming either is Lorentz invariant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorValue
variable {T : Theory}

variable {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {E : T.H → T.U.smooth}
variable {v w : T.U.smooth}

theorem stable (hv : Fixed T v) (A : SL2) : Fixed T (lo T A v) := by
  intro x
  change T.U.trans x (T.U.lor A v) = T.U.lor A v
  apply (T.U.lor A⁻¹).injective
  rw [T.U.covariant]
  have r : T.U.lor A⁻¹ (T.U.lor A v) = (v : T.H) := by simp
  rw [r,hv]

theorem value_pair (p : Projection T E) (q : Values T E z) (hv : Fixed T v) (hw : Fixed T w)
    {k : Test} (h : ∫ x, k x = 1) (V : T.L) :
    ⟪(w : T.H),z V (v : T.H)⟫_ℂ = ⟪(w : T.H),(T.field V k v : T.H)⟫_ℂ := by
  rw [fixed_pair p q h,same hv,same hw]

theorem transform (r : Rotations T) (p : Projection T E) (q : Values T E z)
    (hv : Fixed T v) (hw : Fixed T w) (V : T.L) (A B : SL2) (m : B.1 = A.1.map conj) :
    ⟪(lo T A w : T.H),z (T.rot (A,B) V) (lo T A v : T.H)⟫_ℂ = ⟪(w : T.H),z V (v : T.H)⟫_ℂ := by
  obtain ⟨k,_,h,_⟩ := unit_test
  have t := (integral_pb A k).trans h
  rw [value_pair p q (stable hv A) (stable hw A) t,value_pair p q hv hw h]
  have g : T.U.lor A (T.field V k v) =
      (T.field (T.rot (A,B) V) (pb A k) (lo T A v) : T.H) := by
    refine r.lor V A B k (pb A k) m (fun x => ?_) v
    change k (lorentz A⁻¹ (lorentz A x)) = k x
    rw [lorentz_inv]
  rw [← g]
  exact (T.U.lor A).inner_map_map _ _

theorem orbit_bound (r : Rotations T) (p : Projection T E) (q : Values T E z)
    (hv : Fixed T v) (hw : Fixed T w) (V : T.L) (A B : SL2) (m : B.1 = A.1.map conj) :
    ‖⟪(w : T.H),z (T.rot (A,B) V) (v : T.H)⟫_ℂ‖ ≤
      ‖(w : T.H)‖ * (‖z V‖ * ‖(v : T.H)‖) := by
  have a := transform r p q (stable hv A⁻¹) (stable hw A⁻¹) V A B m
  have u (y : T.U.smooth) : lo T A (lo T A⁻¹ y) = y := by
    change (lo T A * lo T A⁻¹) y = y
    rw [← lo_mul,mul_inv_cancel,lo_one,Module.End.one_apply]
  rw [u,u] at a
  rw [a]
  refine (norm_inner_le_norm _ _).trans ?_
  change ‖T.U.lor A⁻¹ (w : T.H)‖ * ‖z V (T.U.lor A⁻¹ (v : T.H))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_left ((z V).le_opNorm _ |>.trans_eq
    (by rw [LinearIsometryEquiv.norm_map])) (norm_nonneg _)

#print axioms SectorValue.stable
#print axioms SectorValue.value_pair
#print axioms SectorValue.transform
#print axioms SectorValue.orbit_bound
end SectorValue

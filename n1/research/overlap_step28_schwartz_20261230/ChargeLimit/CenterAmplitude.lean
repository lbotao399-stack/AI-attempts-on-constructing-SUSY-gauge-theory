import ChargeLimit.CenterReading
import ChargeLimit.ContactAnomaly

/-! The axial phase disappears at the weighted integrand on the
article's index window. A singular fermion matrix may contribute. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Center
open Contact (C)
variable {N : ℕ+} {D M : FieldOp N} {A X : Grassmann N} {i j p q : Component N}

open Equation (Mark Edge)
variable {U : GaugeField (N*2)} {c : SU2 → ℝ} {β : ℝ} {x : Lattice N}

open Contact (turn)
open Finite (IndexWindow)

def coefficient (β : ℝ) (c : SU2 → ℝ) (U : GaugeField (N*2)) : Grassmann N →ₗ[ℂ] ℂ :=
  (wilsonWeight β c U : ℂ) • fiber (opposite N) (fermionLinks U)

lemma coefficient_turn (hw : IndexWindow N c) (β : ℝ)
    (U : GaugeField (N*2)) (X : Grassmann N) :
    coefficient β c U (turn N X) = coefficient β c U X := by
  by_cases h : wilsonWeight β c U = 0
  · simp [coefficient,h]
  obtain ⟨hr,j,hj⟩ := hw β U h
  have t := fiber_rotation (opposite N) (fermionLinks U) hr (Real.pi/2) X
  rw [site_quarter] at t
  change fiber (opposite N) (fermionLinks U) (turn N X) =
    Contact.anomaly (opposite N) (fermionLinks U) * _ at t
  rw [Contact.anomaly_one hj,one_mul] at t
  rw [coefficient,LinearMap.smul_apply,LinearMap.smul_apply,t]

theorem cancel (hw : IndexWindow N c) (β : ℝ) {v z : ℂ}
    (h : turn N X = v • X) (k : turn N A = z • A) (hne : v*z ≠ 1)
    (U : GaugeField (N*2)) : coefficient β c U (X * A) = 0 := by
  have e := coefficient_turn hw β U (X*A)
  rw [map_mul,h,k,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul] at e
  exact (mul_eq_zero.mp (show (v*z-1) * coefficient β c U (X*A) = 0 from by
    rw [sub_mul,one_mul,e,sub_self])).resolve_left (sub_ne_zero.mpr hne)

end ChargeLimit.Center

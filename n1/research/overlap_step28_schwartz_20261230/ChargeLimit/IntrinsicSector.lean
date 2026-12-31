import ChargeLimit.IntrinsicForced

/-! On a fixed interacting Wightman theory, a charge realization has
nonzero leading coefficient and is unique up to one common phase,
including the operators on the given dense domain. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}

theorem z_ne (W : IsWightman R) (hi : Interacting R) (A : Supersymmetry R) :
    A.z ≠ 0 := by
  obtain ⟨B⟩ := test_family_exists
  exact (sector_active W A hi B).leading ((two_point_iff W _ _).mpr A.conserved)
    (active_coefficients W (connected_of_interacting _ hi) A)

theorem unique_phase (W : IsWightman R) (hi : Interacting R)
    (A C : Supersymmetry R) : ∃! t : ℂ, Born.Phase A C t := by
  obtain ⟨B⟩ := test_family_exists
  have hz := z_ne W hi A
  have hu : C.z = C.z / A.z * A.z := (div_mul_cancel₀ _ hz).symm
  have hv := (sector_active W A hi B).projective
    ((two_point_iff W _ _).mpr A.conserved) hz ((two_point_iff W _ _).mpr C.conserved)
  exact ⟨_,parallel_phase W (connected_of_interacting _ hi) hu hv,fun _ h =>
    mul_right_cancel₀ hz (h.z.symm.trans hu)⟩

def Normal (A : Supersymmetry R) := A.w = (‖A.w‖:ℂ)

lemma normal_unique (W : IsWightman R) (hi : Interacting R)
    {A C : Supersymmetry R} (ha : Normal A) (hc : Normal C) : A = C := by
  obtain ⟨t,h,_⟩ := unique_phase W hi A C
  have he : ‖C.w‖ = ‖A.w‖ := by rw [h.w,norm_mul,h.unit,one_mul]
  exact h.unique (ha.trans ((congrArg Complex.ofReal he.symm).trans hc.symm))

theorem normalized (W : IsWightman R) (hi : Interacting R) (A : Supersymmetry R) :
    ∃! C : Supersymmetry R, Normal C := by
  let C := rotate A (Ordered.phase A.w) (phase_conj A.w_ne)
  have hw : C.w = (‖A.w‖:ℂ) := phase_mul A.w_ne
  have hc : Normal C := by
    rw [Normal,hw,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact ⟨C,hc,fun _ h => normal_unique W hi h hc⟩

end ChargeLimit.Intrinsic

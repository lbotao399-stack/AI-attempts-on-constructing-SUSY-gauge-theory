import ChargeCalibration.Current

namespace ChargeCalibration
open XuGap.ActualFiniteSU2OverlapU01

/-- Reflection of the index of a Dirac-matrix family by P. -/
noncomputable def mirror (n : Four) (l j : Fin 4) : ℂ :=
  (if l = j then 1 else 0) - 2 * n l * n j

noncomputable def mix (n : Four) (A : Fin 4 → Dirac) (l : Fin 4) :=
  ∑ j, mirror n l j • A j

noncomputable def gradient (n : Four) (j : Fin 4) :=
  gammaSpin j - (4 * n j) • slash n

theorem mix_eq (n : Four) (A : Fin 4 → Dirac) (l : Fin 4) :
    mix n A l = A l - (2 * n l) • (∑ j, n j • A j) := by
  simp [mix, mirror, sub_smul, ite_smul, mul_smul, Finset.sum_sub_distrib,
    Finset.smul_sum]

theorem mix_gamma (n : Four) (l : Fin 4) :
    mix n gammaSpin l = reflected n l := mix_eq n gammaSpin l

theorem normal_gradient {n : Four} (hn : ∑ j, (n j)^2 = 1) :
    ∑ j, n j • gradient n j = (-3 : ℂ) • slash n := by
  have h : ∑ j, n j * (4 * n j) = 4 := by
    simp_rw [show ∀ z : ℂ, z * (4*z) = 4*z^2 from fun _ => by ring]
    rw [← Finset.mul_sum, hn, mul_one]
  simp only [gradient, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, h]
  change slash n - (4 : ℂ) • slash n = _
  module

theorem mix_gradient {n : Four} (hn : ∑ j, (n j)^2 = 1) (l : Fin 4) :
    mix n (gradient n) l = combined n l := by
  rw [mix_eq, normal_gradient hn, gradient, combined]
  module

end ChargeCalibration

#print axioms ChargeCalibration.mix_eq
#print axioms ChargeCalibration.mix_gamma
#print axioms ChargeCalibration.normal_gradient
#print axioms ChargeCalibration.mix_gradient

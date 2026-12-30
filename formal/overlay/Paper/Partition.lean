import Paper.Wilson

/-! # The normalization of the lattice integral of the target theorem -/
namespace Paper
open Matrix Complex MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {N : ℕ+}
/-- The Berezin integral of `exp (½ λᵀ C λ)`. It fixes the orientation of the gluino variables. -/
def massIntegral (N : ℕ+) : ℂ := berezin (gaussian (onSpin (N:=N) chargeConj))
lemma mass_ne : massIntegral N ≠ 0 := (gaussian_both (field_unit (N:=N)) charge_transpose).2
/-- The Berezin integral and the Pfaffian agree up to the constant that `C` fixes. -/
lemma gaussian_pfaffian {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (e : ι × Bool ≃ n) (C D : Matrix n n ℂ)
    (hD : IsStarNormal D) (h : Dᵀ*C=C*D) : berezinOn (gaussianOn (C*D))*pfaffian e C=pfaffian e (C*D)*berezinOn (gaussianOn C) := by
  obtain ⟨p,hp⟩ := exists_sqrt D hD
  have a : C*D=(Polynomial.aeval D p)ᵀ*C*Polynomial.aeval D p := by
    rw [transpose_aeval,intertwine_aeval h,mul_assoc,hp]
  rw [a,← gaussian_subst,berezin_subst,pfaffian_congr]; ring
lemma massless (cut : Lattice N) (U : GaugeField N) : massive cut U 0=overlap cut U := by unfold massive; simp
theorem gluino_berezin (cut : Lattice N) (U : GaugeField N) (h : Regular U) (m : ℝ) :
    berezin (gaussian (onSpin chargeConj*massive cut U m))=gluinoIntegral cut U m 0*massIntegral N := by
  have k := gaussian_pfaffian (pairs N) (onSpin chargeConj) (massive cut U m) (massive_normal cut U h m) (massive_transpose cut U h m)
  unfold gluinoIntegral
  rw [add_zero,div_mul_eq_mul_div,eq_div_iff charge_ne]
  exact k
/-- The denominator of the expectation values in the target theorem is a positive number times `massIntegral`. -/
theorem partition_function (β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1)=functional (wilsonFamily N β h) (opposite N) 0 0 (fun _ => 1)*massIntegral N := by
  unfold latticeIntegral functional
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  by_cases d : (wilsonFamily N β h).density U=0
  · have : wilsonWeight β c U=0 := d
    simp [d,this]
  · have k := gluino_berezin (opposite N) (fermionLinks U) ((wilsonFamily N β h).regular U d) 0
    rw [massless] at k
    change (wilsonWeight β c U:ℂ)*berezin (gaussian _*1)=(wilsonWeight β c U:ℂ)*1*_*_
    rw [mul_one,mul_one,mul_assoc]
    exact congrArg _ k
end
end Paper

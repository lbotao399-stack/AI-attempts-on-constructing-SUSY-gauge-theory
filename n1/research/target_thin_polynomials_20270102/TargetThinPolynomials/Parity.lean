import TargetThinPolynomials.Framed

/-! Turning by the central angle changes the sign of each odd monomial. Neither the absolute coefficient cost nor the microscopic radius increases. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction

theorem parity_word (l : List (Component N)) :
    gluinoParity (word l) = ((-1:ℂ)^l.length) • word l := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    have hi : gluinoParity (gen i) = -gen i := by
      simp only [gen, gluinoParity, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply,
        LinearMap.id_apply, map_neg]
    change gluinoParity (gen i * word l) = _ • (gen i * word l)
    simp only [map_mul, hi, ih, List.length_cons, pow_succ, neg_mul, mul_smul_comm]
    simp

theorem costs.parity (h : costs q B A) : costs q B (fun U => gluinoParity (A U)) := by
  obtain ⟨ι,hι,P,b,hq,hb,hs,he⟩ := h
  refine ⟨ι,hι,P,b,hq,hb,hs,fun U => ?_⟩
  obtain ⟨u,hu,hr⟩ := he U
  refine ⟨fun i => u i * (-1:ℂ)^(P i).length, fun i => ?_, ?_⟩
  · simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one] using hu i
  simp only [hr, map_sum, map_smul, parity_word, smul_smul]

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.parity_word
#print axioms TargetThinPolynomials.costs.parity

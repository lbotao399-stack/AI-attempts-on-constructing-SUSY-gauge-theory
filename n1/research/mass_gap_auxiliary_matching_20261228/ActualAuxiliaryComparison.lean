import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
namespace XuGap.ActualAuxiliaryComparison
noncomputable section

/-- Functional (3)–(4). The input is an actual one-step whole-array
comparison with a common birth. A reserve in the long-cover rate
pays the complete local multiplicative factor. -/
theorem lift_difference_step (c u v B K Knext D Dnext : ℝ)
    (hc : 0<c) (hu : 0≤u) (hv : 3*u≤v)
    (hB : 0≤B) (hK : 0≤K) (hKn : Knext≤B*K)
    (hreserve : B^2≤Real.exp (c*u/4))
    (hsmall : Real.exp (-c*u/4)≤1/2)
    (hD : D≤B*(Dnext+Real.exp (-c*u)*Knext))
    (hnext : Dnext≤Knext*Real.exp (-c*v/2)) :
    D≤K*Real.exp (-c*u/2) := by
  have hsum : 0≤Real.exp (-c*v/2)+Real.exp (-c*u) := by positivity
  have h1 : D≤B^2*K*(Real.exp (-c*v/2)+Real.exp (-c*u)) := by
    calc
      D ≤ B*(Dnext+Real.exp (-c*u)*Knext) := hD
      _ ≤ B*(Knext*Real.exp (-c*v/2)+Real.exp (-c*u)*Knext) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hnext _) hB
      _ = B*(Knext*(Real.exp (-c*v/2)+Real.exp (-c*u))) := by ring
      _ ≤ B*((B*K)*(Real.exp (-c*v/2)+Real.exp (-c*u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKn hsum) hB
      _ = _ := by ring
  have h2 : Real.exp (c*u/4)*Real.exp (-c*v/2)≤
      Real.exp (-c*u/2)*Real.exp (-c*u/4) := by
    rw [←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hc.le hu, mul_nonneg hc.le (sub_nonneg.mpr hv)]
  have h3 : Real.exp (c*u/4)*Real.exp (-c*u)=
      Real.exp (-c*u/2)*Real.exp (-c*u/4) := by
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  calc
    D≤ B^2*K*(Real.exp (-c*v/2)+Real.exp (-c*u)) := h1
    _ ≤ Real.exp (c*u/4)*K*(Real.exp (-c*v/2)+Real.exp (-c*u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hreserve hK) hsum
    _ = K*(Real.exp (c*u/4)*Real.exp (-c*v/2)+Real.exp (c*u/4)*Real.exp (-c*u)) := by ring
    _ ≤ K*(Real.exp (-c*u/2)*Real.exp (-c*u/4)+Real.exp (-c*u/2)*Real.exp (-c*u/4)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h2 _ |>.trans_eq (by rw [h3])) hK
    _ = K*Real.exp (-c*u/2)*(2*Real.exp (-c*u/4)) := by ring
    _ ≤ K*Real.exp (-c*u/2)*1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := mul_one _

/-- Uniform in birth depth, on the actual finite comparison recurrence. -/
theorem lift_difference_history (N : ℕ) (c : ℝ) (u B K D : ℕ→ℝ)
    (hc:0<c) (hu:∀ s,0≤u s) (hv:∀ s,3*u s≤u (s+1))
    (hB:∀ s,0≤B s) (hK:∀ s,0≤K s) (hKn:∀ s,K (s+1)≤B s*K s)
    (hreserve:∀ s,(B s)^2≤Real.exp (c*u s/4))
    (hsmall:∀ s,Real.exp (-c*u s/4)≤1/2)
    (hD:∀ s<N,D s≤B s*(D (s+1)+Real.exp (-c*u s)*K (s+1)))
    (hbirth:D N≤K N*Real.exp (-c*u N/2)) :
    ∀ s≤N,D s≤K s*Real.exp (-c*u s/2) := by
  have aux : ∀ k s, s+k=N → D s≤K s*Real.exp (-c*u s/2) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simp only [Nat.add_zero] at hs
      rw [hs]
      exact hbirth
    | succ k ih =>
      intro s hs
      apply lift_difference_step c (u s) (u (s+1)) (B s) (K s) (K (s+1))
        (D s) (D (s+1)) hc (hu s) (hv s) (hB s) (hK s) (hKn s) (hreserve s) (hsmall s)
        (hD s (by omega))
      exact ih (s+1) (by omega)
  intro s hs
  exact aux (N-s) s (by omega)

end
end XuGap.ActualAuxiliaryComparison
#print axioms XuGap.ActualAuxiliaryComparison.lift_difference_step
#print axioms XuGap.ActualAuxiliaryComparison.lift_difference_history

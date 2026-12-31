import ChargeLimit.HeatStationary

/-! Self-duality of the future cone with our Euclidean momentum
pairing. A direction separating a forbidden momentum at a fixed
cut can translate the whole suffix arbitrarily far in the tube. -/
noncomputable section
open Paper Complex Filter MeasureTheory Set FourierTransform
open scoped Topology SchwartzMap FourierTransform InnerProductSpace
namespace ChargeLimit.Heat
open Ordered Tubes
variable {k : ℕ} {H : ComplexPoints k → ℂ} {N : ℕ} {C : ℝ} {z : ComplexPoints k}
  {F : Functional k} {φ : 𝓢(Bundle k,ℂ)}

open Physical
variable {n : ℕ} {p v : X}

lemma time_space (s : ℝ) : spacePart (atTime s) = 0 := by
  ext i
  exact congrFun (space_atTime s) i

lemma time_future {s : ℝ} (hs : 0 < s) : strictFuture (atTime s) := by
  rw [strict_iff,time_atTime,time_space,norm_zero]
  exact hs

lemma separate (hn : n ≠ 0) (hp : p ∉ allowed n) :
    ∃ v : X, weakFuture v ∧ ⟪v,p⟫_ℝ < 0 := by
  have ht : p 3 < ‖spacePart p‖ := by
    by_contra! h
    exact hp ⟨fun he => (hn he).elim,weak_iff.mpr h⟩
  rcases (norm_nonneg (spacePart p)).eq_or_lt with hz|hz
  · refine ⟨atTime 1,weak_iff.mpr (time_future one_pos).gap.le,?_⟩
    rw [split_inner,time_space,time_atTime,inner_zero_left,zero_add,one_mul]
    exact ht.trans_eq hz.symm
  let v := atTime (‖spacePart p‖ + p 3) - p
  have hv : v 3 = ‖spacePart p‖ := by simp [v]
  have he : spacePart v = -spacePart p := by
    change spacePart (atTime _) - spacePart p = _
    rw [time_space,zero_sub]
  refine ⟨v,weak_iff.mpr (by rw [he,norm_neg,hv]),?_⟩
  rw [split_inner,hv,he,inner_neg_left,real_inner_self_eq_norm_sq]
  nlinarith [mul_lt_mul_of_pos_left ht hz]

lemma imaginary_smul (a : Bundle k) (s : ℝ) :
    imaginary ((s:ℂ) • I • realAxis a) = s • a := by
  ext i μ
  simp [imaginary,realAxis]

lemma imaginary_I (a : Bundle k) : imaginary (I • realAxis a) = a := by
  simpa using imaginary_smul a 1

lemma suffix_forward (k n : ℕ) (hv : weakFuture v) {s : ℝ} (hs : 0 ≤ s) :
    forward ((s:ℂ) • I • realAxis (diagonal k n v)) := by
  intro i j hij
  rw [imaginary_smul,PiLp.smul_apply,PiLp.smul_apply,← smul_sub,diagonal_apply,diagonal_apply]
  apply weak_closed_smul _ hs
  split_ifs with h1 h2 h2
  · simp [weakFuture,lorentzForm]
  · rwa [sub_zero]
  · exact (h1 (h2.trans (Fin.le_def.mp hij.le))).elim
  · simp [weakFuture,lorentzForm]

lemma negative_exponent (ξ a : Bundle k) (ha : ⟪a,ξ⟫_ℝ < 0) :
    0 < (exponent k (I • realAxis a) ξ).re := by
  rw [exponent_real,imaginary_I]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) ha

end ChargeLimit.Heat

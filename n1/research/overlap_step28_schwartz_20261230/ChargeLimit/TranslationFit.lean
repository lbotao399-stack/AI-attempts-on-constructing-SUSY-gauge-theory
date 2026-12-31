import ChargeLimit.Invisible
import ChargeLimit.ProbeRank

/-! Invariance of the residuals in a limiting direction. Although the
coefficients are global, this identity is pointwise in the probe. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

lemma residual_mix (u v : T.domain) (n : ℕ) {f : Test} (hf : f ∈ supported n) (x d : Fit)
    (r t : ℂ) (s : Slot) (hz : residual u v n f (d 0) (d 1) (d 2) 0 s = 0)
    (h : ∀ α, Silent (leftTest T (d 0) (d 1) α) ∧ Silent (rightTest T (d 0) (d 1) α)) :
    residual u v n f ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) t s =
      residual u v n f (x 0) (x 1) (x 2) t s := by
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases s with
  | div α =>
    simp only [residual,element_eq] at hz
    rw [residual,residual,div_mix T x d r,element_eq,element_eq,map_add,map_smul,hz,
      smul_zero,add_zero]
  | single α b =>
    simp only [residual,element_eq,sub_eq_zero] at hz
    rw [residual,residual,single_mix T x d r,variation_mix T x d r,element_eq,element_eq,
      map_add,map_smul,hz,smul_eq_mul,add_sub_add_right_eq_sub]
  | mixed α β l =>
    rw [residual,residual,left_mix T x d r,right_mix T x d r,
      double_shift (odd_left T _ _ _) (odd_right T _ _ _) (h α).1 (h β).2 _ _ _ hf]
  | pure α β l =>
    rw [residual,residual,left_mix T x d r α,left_mix T x d r β,
      double_shift (odd_left T _ _ _) (odd_left T _ _ _) (h α).1 (h β).1 _ _ _ hf]

namespace TestFamily
open CoreDomain
variable (B : TestFamily) {W : IsWightman T} (V : Kinematics T)
  (V' : Kinematics (model V))

lemma error_core (q : B.Equation) (z y w t : ℂ) :
    B.errorAt V' q z y w t = B.errorAt V q z y w t := by
  rcases q with ⟨p,s⟩
  cases s <;> simp only [errorAt,residual,spectator,element,doubleAt,singleAt,twice,
    incl_variation V,incl_drift V,incl_inner V,incl_div,δ,LinearMap.sub_apply,
    Module.End.mul_apply,LinearMap.smul_apply,LinearMap.add_apply,map_sub,map_smul,
    map_add,incl_field,incl_vec,leftTest,rightTest,incl_current,incl_star]

theorem error_mix_on_words (D : WordDomain W) (x d : Fit) (r t : ℂ) (q : B.Equation)
    (ht : Cells.trace (kin W) (d 0) (d 1) = 0)
    (hz : ∀ j, B.errorAt (kin W) j (d 0) (d 1) (d 2) 0 = 0) :
    B.errorAt (kin W) q ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) t =
      B.errorAt (kin W) q (x 0) (x 1) (x 2) t := by
  have hs := (B.all_equations _ _ _ _ _).mp hz
  rw [zero_smul] at hs
  exact residual_mix _ _ _ (B.inside _ q.1.2.1.property) x d r t q.2 (hz q) (B.silent D ht hs)

theorem error_mix (W : IsWightman T) (x d : Fit) (r t : ℂ) (q : B.Equation)
    (ht : Cells.trace (kin W) (d 0) (d 1) = 0)
    (hz : ∀ j, B.errorAt (kin W) j (d 0) (d 1) (d 2) 0 = 0) :
    B.errorAt (kin W) q ((x+r•d) 0) ((x+r•d) 1) ((x+r•d) 2) t =
      B.errorAt (kin W) q (x 0) (x 1) (x 2) t := by
  let U := kin (wightman (kin W) W)
  rw [← B.error_core (kin W) U,← B.error_core (kin W) U q (x 0)]
  exact B.error_mix_on_words (W:=wightman (kin W) W) (word_domain (kin W) (base W)) x d r t q
    ((CoreDomain.trace _ U _ _).trans ht) (fun j => (B.error_core _ U j _ _ _ _).trans (hz j))

end TestFamily
end ChargeLimit.Physical

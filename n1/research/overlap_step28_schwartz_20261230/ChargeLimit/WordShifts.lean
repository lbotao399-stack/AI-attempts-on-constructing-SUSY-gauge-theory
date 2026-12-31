import ChargeLimit.WordGram
import ChargeLimit.MomentDoubling

/-! Reflection and the semigroup law are tested only through Gram
entries. They need not hold as literal equalities of representatives.
Subexponential diagonal growth suffices for contractivity. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

def SlowGrowth (G : Entries D) (S : ℝ → Three → D → D) :=
  ∀ x, ∀ c : ℝ, 0 < c → ∃ M, ∀ t, 0 < t →
    wordNorm G (S t 0 x) ≤ M * Real.exp (c*t)

def StepTest (G : Entries D) (S : ℝ → Three → D → D) :=
  ∀ t, 0 < t → ∀ a, ‖a‖ ≤ t → ∀ x,
    wordNorm G (S t a x - S t 0 x) ≤ wordNorm G (x - S t 0 x)

structure ShiftLaw (G : Entries D) (S : ℝ → Three → D → D) : Prop where
  reflect : ∀ t, 0 < t → ∀ a x y, G x (S t a y) = G (S t (-a) x) y
  sum : ∀ s t, 0 < s → 0 < t → ∀ a b x y, G x (S (s+t) (a+b) y) = G x (S s a (S t b y))
  growth : SlowGrowth G S
  origin : ∀ x, Tendsto (fun t => (G x (S t 0 x)).re) (𝓝[>] 0) (𝓝 (G x x).re)

theorem slow_of_bounded (h : ∀ x, ∃ M, ∀ t, 0 < t → wordNorm G (S t 0 x) ≤ M) :
    SlowGrowth G S := by
  intro x c hc
  obtain ⟨M,hM⟩ := h x
  have hm := (Real.sqrt_nonneg _).trans (hM 1 one_pos)
  exact ⟨M,fun t ht => (hM t ht).trans
    (le_mul_of_one_le_right hm (Real.one_le_exp_iff.mpr (mul_nonneg hc.le ht.le)))⟩

namespace ShiftLaw
variable (h : ShiftLaw G S) (C : Carrier G)
include h

lemma collapse (ht : 0 < t) (a : Three) (x : D) :
    G (S t a x) (S t a x) = G x (S (t+t) 0 x) := by
  have he := h.sum t t ht ht (-a) a x x
  rw [neg_add_cancel,h.reflect _ ht,neg_neg] at he
  exact he.symm

lemma double (ht : 0 < t) (a : Three) (x : D) :
    ‖C.eval (S t a x)‖ ^ 2 ≤ ‖C.eval x‖ * ‖C.eval (S (t+t) 0 x)‖ := by
  rw [← C.square,h.collapse ht,← C.form]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem contract (ht : 0 < t) (a : Three) (x : D) :
    ‖C.eval (S t a x)‖ ≤ ‖C.eval x‖ := by
  have hd := Doubling.contract (f:=fun u => ‖C.eval (S u 0 x)‖)
    (norm_nonneg (C.eval x)) (fun _ _ => norm_nonneg _)
    (by simp_rw [C.length]; exact h.growth x) (fun _ hu => h.double C hu 0 x)
  have he : ‖C.eval (S t a x)‖ = ‖C.eval (S t 0 x)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← C.square,← C.square,h.collapse ht,h.collapse ht]
  exact he.trans_le (hd t ht)

def linear (h : ShiftLaw G S) (C : Carrier G) (ht : 0 < t) (a : Three) : D →ₗ[ℂ] C.H where
  toFun x := C.eval (S t a x)
  map_add' x y := C.words.total.eq_of_inner_right ℂ fun w => by
    rw [inner_add_right,C.form,C.form,C.form,h.reflect _ ht,h.reflect _ ht,h.reflect _ ht,map_add]
  map_smul' c x := C.words.total.eq_of_inner_right ℂ fun w => by
    rw [RingHom.id_apply,inner_smul_right,C.form,C.form,h.reflect _ ht,h.reflect _ ht,map_smul]
    rfl

end ShiftLaw
end ChargeLimit.Heat

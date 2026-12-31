import ChargeLimit.FreeGramAxis

/-! The exact 24 by 24 free matrix at unit time separation. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Matrix.Norms.L2Operator Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.FreeGram
open Cube Tubes
variable {x : Space} {d e : Cube.Pair} {i j k l α β : Fin 4} {a b : Cube.Input}
variable {g : Test} {p : Space × Space}

lemma axis_tensor (d e : Cube.Pair) :
    Born.tensor pole e.val.1 e.val.2 d.val.1 d.val.2 / (clock d * clock e) =
      if d = e then 2 else 0 := by
  rw [Born.exterior,axis_radius,one_pow,div_one]
  simp only [axis_reflected]
  by_cases h : d = e
  · subst e
    rw [if_pos rfl,if_pos rfl,if_neg (ne_of_lt d.property),zero_mul,sub_zero,clock_square,
      mul_div_cancel_right₀ _ (mul_ne_zero (clock_ne d) (clock_ne d)),if_pos rfl]
  have h₁ : e.val.1 = d.val.1 → e.val.2 ≠ d.val.2 :=
    fun hp hq => h (Subtype.ext (Prod.ext hp.symm hq.symm))
  have h₂ : e.val.1 = d.val.2 → e.val.2 ≠ d.val.1 := by
    intro hp hq
    have he := e.property
    rw [hp,hq] at he
    exact lt_asymm d.property he
  have z (i j : Fin 4) (hij : e.val.1 = i → e.val.2 ≠ j) :
      (if e.val.1 = i then sign i else 0) *
      (if e.val.2 = j then sign j else 0) = 0 := by
    by_cases hi : e.val.1 = i
    · rw [if_neg (hij hi),mul_zero]
    rw [if_neg hi,zero_mul]
  rw [z _ _ h₁,z _ _ h₂,sub_zero,mul_zero,zero_div,if_neg h]

def diag (a b : Cube.Input) : ℂ := if a = b then 2 else 0

theorem axis (a b : Cube.Input) : gram pole a b = diag a b := by
  rw [gram_eq,axis_spin,Matrix.neg_apply,neg_div,mul_neg,neg_mul,neg_neg,
    axis_tensor,Matrix.one_apply]
  simp only [diag,Prod.ext_iff,eq_comm (a:=b.2)]
  split_ifs <;> simp_all

lemma cont (hx : x ≠ 0) (a b : Cube.Input) :
    ContinuousAt (fun y => gram y a b) x := by
  simp_rw [gram_eq]
  have hc : ContinuousAt Born.spinLine x :=
    (Born.rad_smooth hx 2).continuousAt.smul Born.slash_smooth.continuous.continuousAt
  exact ((Born.tensor_cont hx _ _ _ _).neg.div_const _).mul
    ((Born.entry b.2 a.2).continuous.continuousAt.comp (hc.mul continuousAt_const))

end ChargeLimit.FreeGram

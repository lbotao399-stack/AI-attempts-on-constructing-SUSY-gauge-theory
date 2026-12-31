import ChargeLimit.Component
import ChargeLimit.SwitchSingle
import ChargeLimit.Selected

/-! Short local tests for the selected components. Work on the word
domain for the polarization step, then transfer *scalar* statements
back to the original theory. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.TestFamily
open Moment
variable (B : TestFamily) {T : QuantumTheory} {W : IsWightman T} {z y w t : ℂ}

lemma short_bras (W : IsWightman T) (x : T.H) (n : ℕ)
    (h : ∀ b : B.Code, b.length ≤ n → ⟪(B.spectator (kin W) b:T.H),x⟫_ℂ = 0)
    (w : Word) (hw : w.length ≤ n) : ⟪(vec (kin W) w:T.H),x⟫_ℂ = 0 := by
  refine B.extend_word (fun v => v.length ≤ n → ⟪(vec (kin W) v:T.H),x⟫_ℂ = 0)
    ?_ (fun b hb => h b (by simpa only [decode,List.length_map] using hb)) w hw
  intro a b l
  simp only [List.length_append,List.length_cons,Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_eq ((regular_word W a b l).continuous.inner
    continuous_const) continuous_const

lemma detect_slot (W : IsWightman T) (n : ℕ) (f : ↥(B.atRadius n)) (s : Slot)
    (h : ∀ b : B.Code, b.length ≤ degree s →
      B.errorAt (kin W) (⟨n,f,b,[]⟩,s) z y w t = 0) : Moment.operator n f z y w t s T = 0 := by
  have hf := supported.compact (B.inside n f.property)
  apply (operator_form n hf z y w t s).detect W
  intro u _ hu
  apply B.short_bras W _ (degree s) _ u hu
  intro b hb
  have he := h b hb
  change residual (B.spectator (kin W) b) (vacuum (kin W)) n f z y w t s = 0 at he
  rw [operator_value W _ _ n hf] at he
  exact he

lemma error_of_slot (W : IsWightman T) (p : B.Probe) (s : Slot)
    (h : Moment.operator p.1 p.2.1 z y w t s T = 0) : B.errorAt (kin W) (p,s) z y w t = 0 := by
  change residual _ _ p.1 p.2.1 z y w t s = 0
  rw [operator_value W _ _ _ (supported.compact (B.inside _ p.2.1.property)),h]
  simp [element]

def Short (q : B.Equation) : Prop :=
  Selected q.2 ∧ q.1.2.2.2 = [] ∧ q.1.2.2.1.length ≤ degree q.2

lemma mixed_of_error (V : Kinematics T) (p : B.Probe) (α β : Fin 2)
    (h : ∀ l, B.errorAt V (p,.mixed α β l) z y w t = 0) :
    B.pairTest V (leftTest T z y α) (rightTest T z y β) (t • mixedWeight α β) p := by
  intro l
  rw [drift_scalar]
  have he := h l
  simp only [errorAt,residual,element,sub_eq_zero] at he
  exact he

lemma pure_of_error (V : Kinematics T) (p : B.Probe) (α β : Fin 2)
    (h : ∀ l, B.errorAt V (p,.pure α β l) z y w t = 0) :
    B.pairTest V (leftTest T z y α) (leftTest T z y β) 0 p := by
  intro l
  rw [drift_zero]
  have he := h l
  simp only [errorAt,residual,element] at he
  exact he

theorem selected_on_words (D : WordDomain W) (ht : Cells.trace (kin W) z y = 0)
    (h : ∀ q, B.Short q → B.errorAt (kin W) q z y w t = 0) :
    ∀ q, B.errorAt (kin W) q z y w t = 0 := by
  have ho (s : Slot) (hs : Selected s) (n : ℕ) (f : ↥(B.atRadius n)) :
      Moment.operator n f z y w t s T = 0 :=
    B.detect_slot W n f s (fun b hb => h (⟨n,f,b,[]⟩,s) ⟨hs,rfl,hb⟩)
  have hd := B.two_divergences (z:=z) (y:=y) W
    (ho (.div 0) (Or.inl rfl)) (ho (.div 2) (Or.inr rfl))
  have hv : DivergenceTest (kin W) z y := by
    intro α f hf u v _ _
    rw [hd α _ hf,LinearMap.zero_apply,Submodule.coe_zero,inner_zero_right]
  have c := (divergence_iff D).mp hv
  obtain ⟨⟨Q,S⟩,p,_⟩ := (Cells.charge_criterion (base W) D c).mpr ht
  have hs : FiniteSingle (kin W) z y w :=
    B.two_variations W c fun n f b => sub_eq_zero.mp (ho (.single 0 b) rfl n f)
  have hm (q : B.Probe) :
      B.pairTest (kin W) (leftTest T z y 0) (rightTest T z y 0) (t • mixedWeight 0 0) q := by
    apply B.mixed_of_error (w:=w)
    intro l
    apply B.error_of_slot W
    exact mixed_labels W q.1 q.2.1 z y w t
      (fun m hm => ho (.mixed 0 0 m) ⟨rfl,rfl,hm⟩ q.1 q.2.1) l
  have hp (q : B.Probe) :
      B.pairTest (kin W) (leftTest T z y 0) (leftTest T z y 0) 0 q := by
    apply B.pure_of_error (w:=w) (t:=t)
    intro l
    apply B.error_of_slot W
    exact pure_labels W q.1 q.2.1 z y w t
      (fun m hm => ho (.pure 0 0 m) ⟨rfl,rfl,hm⟩ q.1 q.2.1) l
  apply (B.all_equations _ _ _ _ _).mpr
  intro q
  have hf := B.inside q.1 q.2.1.property
  exact ⟨fun α => hv α _ (supported.compact hf) _ _ (B.compact _) (B.compact _),
    fun α b => hs q.1 α b _ hf _ _ (B.compact _) (B.compact _),
    fun α β => B.mixed_component D p (t:=t) hm α β q,
    fun α β => B.pure_component D p hp α β q⟩

open CoreDomain in
theorem short_equations (W : IsWightman T) (z y w t : ℂ) (ht : Cells.trace (kin W) z y = 0) :
    (∀ q, B.Short q → B.errorAt (kin W) q z y w t = 0) ↔
      ∀ q, B.errorAt (kin W) q z y w t = 0 := by
  refine ⟨fun h q => ?_,fun h q _ => h q⟩
  let U := kin (wightman (kin W) W)
  rw [← B.error_core (kin W) U]
  exact B.selected_on_words (W:=wightman (kin W) W) (word_domain (kin W) (base W)) ((CoreDomain.trace _ U _ _).trans ht)
    (fun j hj => (B.error_core _ U j _ _ _ _).trans (h j hj)) q

end ChargeLimit.Physical.TestFamily

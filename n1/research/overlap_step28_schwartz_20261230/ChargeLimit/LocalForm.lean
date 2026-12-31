import ChargeLimit.WordSpace

/-! Combining the uniform word length with compact localization and
homogeneous parity. These properties make a bound on spectator
length sufficient, without any finite-dimensional field truncation. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.Moment

structure Form (n : ℕ) (p : Bool) (A : Family) : Prop where
  degree : A ∈ words n
  located : ∀ T, ∃ r, LocalAt T 0 r p (A T)

variable {A B : Family} {m n : ℕ} {p q : Bool} {T : QuantumTheory}

namespace Form

lemma zero (n : ℕ) (p : Bool) : Form n p 0 :=
  ⟨(words _).zero_mem,fun _ => ⟨0,.zero p⟩⟩

lemma field (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    Form 1 (parity l) (fun T => T.field l f) := by
  obtain ⟨r,hr⟩ := supported.exists hf
  exact ⟨Moment.field l hf,fun _ => ⟨r,.field l (supported.within hr)⟩⟩

lemma dagger (l : Paper.Field) {f : Test} (hf : HasCompactSupport (⇑f)) :
    Form 1 (parity l) (fun T => Physical.dagger T l f) := by
  obtain ⟨r,hr⟩ := supported.exists hf
  exact ⟨dagger_mem l hf,fun T => ⟨r,LocalAt.dagger_field T l (supported.within hr)⟩⟩

lemma mono (h : Form m p A) (hn : m ≤ n) : Form n p A :=
  ⟨words_mono hn h.degree,h.located⟩

lemma add (h : Form n p A) (k : Form n p B) : Form n p (A + B) := by
  refine ⟨(words n).add_mem h.degree k.degree,fun T => ?_⟩
  obtain ⟨r,hr⟩ := h.located T
  obtain ⟨s,hs⟩ := k.located T
  exact ⟨max r s,.add (hr.mono (le_max_left _ _)) (hs.mono (le_max_right _ _))⟩

lemma smul (h : Form n p A) (z : ℂ) : Form n p (z • A) := by
  refine ⟨(words n).smul_mem z h.degree,fun T => ?_⟩
  obtain ⟨r,hr⟩ := h.located T
  exact ⟨r,.smul z hr⟩

lemma sub (h : Form n p A) (k : Form n p B) : Form n p (A - B) := by
  rw [sub_eq_add_neg,← neg_one_smul ℂ B]
  exact h.add (k.smul _)

lemma mul (h : Form n p A) (k : Form m q B) : Form (n+m) (xor p q) (A * B) := by
  refine ⟨Moment.mul h.degree k.degree,fun T => ?_⟩
  obtain ⟨r,hr⟩ := h.located T
  obtain ⟨s,hs⟩ := k.located T
  exact ⟨max r s,.mul (hr.mono (le_max_left _ _)) (hs.mono (le_max_right _ _))⟩

lemma sum {ι : Type*} (s : Finset ι) {A : ι → Family} (h : ∀ i ∈ s, Form n p (A i)) :
    Form n p (fun T => ∑ i ∈ s, A i T) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero n p
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma action (h : Form n p A) (k : Form m q B) (z : ℂ) :
    Form (n+m) (xor p q) (fun T => δ (A T) (B T) z) := by
  have g := k.mul h
  rw [Nat.add_comm,Bool.xor_comm] at g
  exact (h.mul k).sub (g.smul z)

theorem separating (W : IsWightman T) (h : Form n p A)
    (hz : A T (vacuum (kin W)) = 0) : A T = 0 := by
  obtain ⟨r,hr⟩ := h.located T
  exact hr.separating W hz

theorem detect (W : IsWightman T) (h : Form n p A)
    (hz : ∀ w : Word, CompactWord w → w.length ≤ n →
      ⟪(vec (kin W) w:T.H),(A T (vacuum (kin W)):T.H)⟫_ℂ = 0) : A T = 0 := by
  have ha (B : Family) (hb : B ∈ words n) :
      ⟪(B T (vacuum (kin W)):T.H),(A T (vacuum (kin W)):T.H)⟫_ℂ = 0 := by
    induction hb using Submodule.span_induction with
    | mem _ hb =>
      obtain ⟨w,hw,hl,rfl⟩ := hb
      exact hz w hw hl
    | zero => simp
    | add _ _ _ _ ih ik =>
      rw [Pi.add_apply,LinearMap.add_apply,Submodule.coe_add,inner_add_left,ih,ik,add_zero]
    | smul z _ _ ih =>
      rw [Pi.smul_apply,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,ih,mul_zero]
  exact h.separating W (Subtype.ext (inner_self_eq_zero.mp (ha A h.degree)))

end Form
end ChargeLimit.Physical.Moment

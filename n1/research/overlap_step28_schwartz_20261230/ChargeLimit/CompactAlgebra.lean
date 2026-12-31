import ChargeLimit.Leibniz
import ChargeLimit.Momentum

/-! The compact local algebra needs a hypothesis on one elementary
insertion. The nested radii are chosen after that insertion is fixed.
The derivation law on words is a consequence. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {A B C D : Op T} {s t : ℂ} {J K : Current T}
  {k : Fin 4 → ℂ}

def Fixed (J : Current T) (A : Op T) (s : ℂ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ j in atTop, δ (J.J standard i) A s = δ (J.J standard j) A s

theorem Fixed.mul (h : Fixed J A s) (g : Fixed J B t) : Fixed J (A*B) (s*t) := by
  filter_upwards [h,g] with i hi gi
  filter_upwards [hi,gi] with j hj gj
  rw [δ_mul,δ_mul _ _ _ s t,hj,gj]

theorem fixed_field (W : Kinematics T) (J : Current T) (l : Paper.Field) (f : Test)
    (hf : HasCompactSupport (⇑f)) : Fixed J (T.field l f) (sign (parity l)) := by
  obtain ⟨r,hr⟩ := (show IsCompact (tsupport f) from hf).exists_bound_of_continuousOn
    (f:=id) continuousOn_id
  have hs : Within 0 (max 1 r) f := fun x hx => by simpa using (hr x hx).trans (le_max_right _ r)
  obtain ⟨c,hc⟩ := J.plateau W standard standard
  have he := length_top.eventually (eventually_ge_atTop (c * max 1 r))
  filter_upwards [he] with i hi
  filter_upwards [he] with j hj
  exact LinearMap.ext (hc _ (le_max_left _ _) i j hi hj _ _ hs)

lemma compact_head {e : Paper.Field × Test} {w : Word} (h : CompactWord (e::w)) :
    HasCompactSupport (⇑e.2) := h e (List.mem_cons_self ..)
lemma compact_tail {e : Paper.Field × Test} {w : Word} (h : CompactWord (e::w)) :
    CompactWord w := fun _ ha => h _ (List.mem_cons_of_mem e ha)

theorem fixed_word (W : Kinematics T) (J : Current T) (w : Word) (hw : CompactWord w) :
    Fixed J (product T w) (sign (grade w)) := by
  induction w with
  | nil => simp [Fixed,product,grade,sign]
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    rw [product,grade,sign_xor]
    exact (fixed_field W J l f (compact_head hw)).mul (ih (compact_tail hw))

def DoubleAction (J K : Current T) (k : Fin 4 → ℂ) (A B : Op T) (s : ℂ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ u v : T.domain,
    ⟪(u:T.H),(twice (J.J standard) (K.J standard) i j A s v:T.H)⟫_ℂ = drift k A B u v

def ClosureLaw (J K : Current T) (k : Fin 4 → ℂ) : Prop :=
  ∀ l f, HasCompactSupport (⇑(f:Test)) →
    DoubleAction J K k (T.field l f) (dagger T l f) (sign (parity l))

theorem DoubleAction.mul (h : DoubleAction J K k A B s) (g : DoubleAction J K k C D t)
    (hB : Adj A B) (hs : s*s = 1)
    (hJA : Fixed J A s) (hKA : Fixed K A s) (hJC : Fixed J C t) (hKC : Fixed K C t) :
    DoubleAction J K k (A*C) (D*B) (s*t) := by
  filter_upwards [h,g,hJA,hKA,hJC,hKC] with i ha hc ha₁ ha₂ hc₁ hc₂
  filter_upwards [ha,hc,ha₁,ha₂,hc₁,hc₂] with j ha' hc' hj hk hj' hk'
  intro u v
  rw [twice_mul _ _ _ _ _ _ hs hj hk hj' hk',LinearMap.add_apply,Submodule.coe_add,
    inner_add_right,Module.End.mul_apply,Module.End.mul_apply,← hB,ha',hc',drift_mul]

theorem ClosureLaw.word (W : Kinematics T) (h : ClosureLaw J K k) (w : Word)
    (hw : CompactWord w) : DoubleAction J K k (product T w) (reverseProduct T w)
      (sign (grade w)) := by
  induction w with
  | nil => simp [DoubleAction,product,reverseProduct,grade,sign,drift_one]
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    have hf := compact_head hw
    have ht := compact_tail hw
    rw [product,reverseProduct,grade,sign_xor]
    exact (h l f hf).mul (ih ht) (field_adj W l f) (sign_sq _)
      (fixed_field W J l f hf) (fixed_field W K l f hf) (fixed_word W J w ht) (fixed_word W K w ht)

/-- In the inner slot we have an ordinary vector, already equal to
the limiting charge once the inner cutoff is large enough. -/
theorem Strong.compact {W : Kinematics T} {Q : T.domain →ₗ[ℂ] T.H}
    (h : Strong W J Q) (w : Word) (hw : CompactWord w) :
    ∀ᶠ i in atTop, (δ (J.J standard i) (product T w) (sign (grade w)) (vacuum W):T.H) =
      Q (product T w (vacuum W)) := by
  filter_upwards [fixed_word W J w hw] with i hi
  have ht : Tendsto (fun _ : ℕ =>
      (δ (J.J standard i) (product T w) (sign (grade w)) (vacuum W):T.H)) atTop
      (𝓝 (Q (product T w (vacuum W)))) :=
    (h w standard).congr' (hi.mono fun j he =>
      congrArg (fun L : Op T => (L (vacuum W):T.H)) he.symm)
  exact tendsto_nhds_unique tendsto_const_nhds ht

end ChargeLimit.Physical

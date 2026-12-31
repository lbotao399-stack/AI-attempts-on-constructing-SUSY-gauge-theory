import ChargeLimit.Forms

/-! Intertwining a single compact insertion suffices for the Weyl law
on the whole Wightman polynomial domain. We pull the currents back to
the original frame before using the graded product rule. -/
noncomputable section
open Paper Filter Matrix
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : Kinematics T} {z y : ℂ} {c : conserved T z y}
  {Q S : Charge T}

def back (a : X) (A : Spin) : X :=
  -WithLp.toLp 2 (lorentz A⁻¹ *ᵥ a.ofLp)

def undo (W : Kinematics T) (a : X) (A : Spin) : Op T :=
  act W (back a A) A⁻¹

lemma undo_act (W : Kinematics T) (a : X) (A : Spin) (u : T.domain) :
    undo W a A (act W a A u) = u := by
  have he := W.poincare_mul (back a A) a A⁻¹ A
  rw [back,neg_add_cancel,inv_mul_cancel,W.poincare_one] at he
  exact Subtype.ext (congrArg (fun L : T.H ≃ₗᵢ[ℂ] T.H => L u) he.symm)

lemma act_undo (W : Kinematics T) (a : X) (A : Spin) (u : T.domain) :
    act W a A (undo W a A u) = u := by
  apply Subtype.ext
  apply (T.poincare (back a A) A⁻¹).injective
  exact congrArg T.domain.subtype (undo_act W a A (undo W a A u))

lemma undo_adj (W : Kinematics T) (a : X) (A : Spin) :
    Adj (undo W a A) (act W a A) := by
  intro u v
  calc
    _ = ⟪(act W a A u:T.H),(act W a A (undo W a A v):T.H)⟫_ℂ :=
      by rw [act_undo]
    _ = _ := (T.poincare a A).inner_map_map _ _

def pull (W : Kinematics T) (a : X) (A : Spin) (C : Op T) : Op T :=
  undo W a A * C * act W a A

def source (c : conserved T z y) (α : Fin 2) (n : ℕ) : Op T :=
  (direct c α).J standard n

def transported (W : Kinematics T) (c : conserved T z y) (a : X) (A : Spin)
    (α : Fin 2) (n : ℕ) : Op T :=
  ∑ β : Fin 2, (A⁻¹).val α β • pull W a A (source c β n)

def SpinLaw (W : Kinematics T) (c : conserved T z y) : Prop :=
  ∀ (a : X) (A : Spin) (α : Fin 2) (l : Paper.Field) (f : Test), HasCompactSupport (⇑f) →
    ∀ᶠ n in atTop, δ (source c α n) (T.field l f) (sign (parity l)) =
      δ (transported W c a A α n) (T.field l f) (sign (parity l))

theorem SpinLaw.word (h : SpinLaw W c) (a : X) (A : Spin) (α : Fin 2)
    (w : Word) (hw : CompactWord w) :
    ∀ᶠ n in atTop, δ (source c α n) (product T w) (sign (grade w)) =
      δ (transported W c a A α n) (product T w) (sign (grade w)) := by
  induction w with
  | nil => simp [product,grade,sign]
  | cons e w ih =>
    rcases e with ⟨l,f⟩
    filter_upwards [h a A α l f (compact_head hw),ih (compact_tail hw)] with n he ht
    rw [product,grade,sign_xor,δ_mul,δ_mul (transported ..),he,ht]

lemma pull_weak (p : LimitPair W c Q S) (a : X) (A : Spin) (α : Fin 2)
    (u v : T.domain) :
    Tendsto (fun n => ⟪(u:T.H),(pull W a A (source c α n) v:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(act W a A u:T.H), Q α (act W a A v)⟫_ℂ) := by
  simpa only [pull,Module.End.mul_apply,← undo_adj W a A _ _,source] using
    p.weak α (act W a A v) standard (act W a A u)

def rotated (W : Kinematics T) (Q : Charge T) (a : X) (A : Spin) (α : Fin 2)
    (v : T.domain) : T.H := ∑ β : Fin 2, (A⁻¹).val α β • Q β (act W a A v)

lemma transported_weak (p : LimitPair W c Q S) (a : X) (A : Spin) (α : Fin 2)
    (u v : T.domain) :
    Tendsto (fun n => ⟪(u:T.H),(transported W c a A α n v:T.H)⟫_ℂ)
      atTop (𝓝 ⟪(act W a A u:T.H),rotated W Q a A α v⟫_ℂ) := by
  simp only [transported,rotated,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]
  exact tendsto_finsetSum _ fun β _ => (pull_weak p a A β u v).const_mul _

lemma rotated_vacuum (p : LimitPair W c Q S) (a : X) (A : Spin) (α : Fin 2) :
    rotated W Q a A α (vacuum W) = 0 := by
  unfold rotated
  rw [fixed]
  exact Finset.sum_eq_zero fun β _ => by rw [(p.vacuum β _ rfl).1,smul_zero]

lemma compact_spin (p : LimitPair W c Q S) (h : SpinLaw W c)
    (a : X) (A : Spin) (α : Fin 2) (u : T.domain) (w : Word) (hw : CompactWord w) :
    ⟪(u:T.H),Q α (product T w (vacuum W))⟫_ℂ =
      ⟪(act W a A u:T.H),rotated W Q a A α (product T w (vacuum W))⟫_ℂ := by
  have hz := transported_weak p a A α (reverseProduct T w u) (vacuum W)
  rw [rotated_vacuum p,inner_zero_right] at hz
  have ht := (transported_weak p a A α u (product T w (vacuum W))).sub
    (hz.const_mul (sign (grade w)))
  rw [mul_zero,sub_zero] at ht
  rw [← p.adjoint]
  apply tendsto_nhds_unique _ ht
  apply ((p.plus α).outer (product_adj W w) (sign (grade w)) u).congr'
  filter_upwards [h.word a A α w hw] with n hn
  rw [← source,hn]
  simp only [δ,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    Submodule.coe_sub,Submodule.coe_smul,inner_sub_right,inner_smul_right,
    product_adj W w _ _]

/-- Both sides are tested against a fixed vector in the original
domain, so extension from compact words needs only ordinary convergence
of the words and the two adjoint identities. -/
lemma spin_word (p : LimitPair W c Q S) (h : SpinLaw W c) (ht : Tempered T)
    (a : X) (A : Spin) (α : Fin 2) (u : T.domain) (w : Word) :
    ⟪(u:T.H),Q α (product T w (vacuum W))⟫_ℂ =
      ⟪(act W a A u:T.H),rotated W Q a A α (product T w (vacuum W))⟫_ℂ := by
  have hv := Channel.word_cuts W ht w
  have ha := (T.poincare a A).continuous.continuousAt.tendsto.comp hv
  have he (v : T.domain) :
      ⟪(act W a A u:T.H),rotated W Q a A α v⟫_ℂ =
        ∑ β : Fin 2, (A⁻¹).val α β * ⟪S β (act W a A u),T.poincare a A v⟫_ℂ := by
    simp only [rotated,inner_sum,inner_smul_right,← p.adjoint]
    rfl
  rw [he,← p.adjoint]
  have hr := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun β _ =>
    ((tendsto_const_nhds (x:=S β (act W a A u))).inner (𝕜:=ℂ) ha).const_mul ((A⁻¹).val α β)
  apply tendsto_nhds_unique _ hr
  refine ((tendsto_const_nhds (x:=S α u)).inner (𝕜:=ℂ) hv).congr' ?_
  refine Eventually.of_forall fun n => ?_
  dsimp only [Function.comp_apply]
  rw [p.adjoint,compact_spin p h a A α u _ (truncated_compact n w),he]

theorem LimitPair.covariant {W₀ : SectorBase T} (D : WordCore W₀)
    (p : LimitPair (kinBase W₀) c Q S) (h : SpinLaw (kinBase W₀) c)
    (a : X) (A : Spin) (α : Fin 2) (ψ χ : T.domain) (eq : T.poincare a A ψ = χ) :
    T.poincare a A (Q α ψ) = ∑ β, (A⁻¹).val α β • Q β χ := by
  have eq' : χ = act (kinBase W₀) a A ψ := Subtype.ext eq.symm
  subst χ
  clear eq
  induction D ψ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl⟩ := hv
    apply (domain_dense W₀).eq_of_inner_right ℂ
    intro b hb
    obtain ⟨u,hu⟩ : ∃ u, act (kinBase W₀) a A u = (⟨b,hb⟩:T.domain) :=
      ⟨_,act_undo (kinBase W₀) a A _⟩
    have he := spin_word p h W₀.tempered a A α u w
    have hb' : b = (act (kinBase W₀) a A u:T.H) := congrArg T.domain.subtype hu.symm
    rw [hb',act_val,(T.poincare a A).inner_map_map]
    exact he
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy,smul_add,Finset.sum_add_distrib]
  | smul b x _ hx =>
    simp only [map_smul,hx,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end ChargeLimit.Physical

import ChargeLimit.Calibration

/-! A direction satisfying the homogeneous mixed equations and zero
trace has zero charge by positivity. Its finite local actions vanish
at the prescribed radii. There is no bound on the other coefficients. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : IsWightman T} {z y w : ℂ}
  {J : Current T} {c : conserved T z y} {Q S : Charge T}

lemma positive_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) (h : ⟪x,x⟫_ℂ + ⟪y,y⟫_ℂ = 0) : x = 0 ∧ y = 0 := by
  have he : ‖x‖^2 + ‖y‖^2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ),← inner_self_eq_norm_sq (𝕜:=ℂ),
      ← map_add,h,map_zero]
  have hz := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  simpa using hz

theorem LimitPair.zero_of_mixed (p : LimitPair (kin W) c Q S) (D : WordDomain W)
    (h : ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) 0)
    (α : Fin 2) (v : T.domain) : S α v = 0 ∧ Q α v = 0 := by
  apply positive_pair
  have he := (p.plus α).algebra (p.minus α) W D (h α α) v v
  simpa only [Channel.form,LimitPair.plus,LimitPair.minus,momentumForm,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero] using he

def Silent (J : ℕ → Op T) : Prop :=
  ∀ (n : ℕ) (l : Paper.Field) (f : Test), f ∈ supported n →
    δ (J (innerIndex n)) (T.field l f) (sign (parity l)) = 0

lemma Channel.silent (p : Channel (kin W) J) (h : ∀ v, p.q v = 0) : Silent (J.J standard) := by
  intro n l f hf
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  have he := p.action_vector (W:=W) (field_adj (kin W) l f) (field_at (kin W) J l hf)
    (v:=v) (x:=0) (by rw [h,Submodule.coe_zero])
  simpa only [h,LinearMap.zero_apply,map_zero,Submodule.coe_zero,smul_zero,sub_zero] using he

lemma Silent.odd {L : ℕ → Op T} (h : Silent L) {G : Test → Op T} (ho : OddForm T G)
    {n : ℕ} {f : Test} (hf : f ∈ supported n) :
    δ (L (innerIndex n)) (G f) (-1) = 0 := by
  induction ho generalizing f with
  | zero => simp [δ]
  | field l hl => simpa only [hl,sign,if_true] using h n l f hf
  | add _ _ ih ik => rw [δ_add,ih hf,ik hf,zero_add]
  | smul b _ ih => rw [δ_scale,ih hf,smul_zero]
  | conj _ ih => exact ih (supported.conj hf)

theorem TestFamily.silent (B : TestFamily) (D : WordDomain W)
    (ht : Cells.trace (kin W) z y = 0)
    (he : ∀ p, B.Checks (kin W) z y w 0 p) (α : Fin 2) :
    Silent (leftTest T z y α) ∧ Silent (rightTest T z y α) := by
  obtain ⟨c,_,hm⟩ := B.laws D he
  obtain ⟨⟨Q,S⟩,hp,_⟩ := (Cells.charge_criterion (base W) D c).mpr ht
  have hz := hp.zero_of_mixed D hm α
  exact ⟨(hp.plus α).silent (W:=W) (fun v => (hz v).2),
    (hp.minus α).silent (W:=W) (fun v => (hz v).1)⟩

end ChargeLimit.Physical

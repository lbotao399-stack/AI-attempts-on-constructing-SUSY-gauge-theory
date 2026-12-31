import ChargeLimit.Forms

/-! The action on the bilinear is reduced to a single compact-field
identity at finite radius. All other insertions can already be Schwartz. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : Kinematics T} {z y : ℂ}
  {c : conserved T z y} {Q S : Charge T}

def variation (T : QuantumTheory) (w : ℂ) (α : Fin 2) (u : Bool) (f : Test)
    (ψ χ : T.domain) : ℂ :=
  if u then w * ∑ ρ, ∑ σ, ∑ β,
    (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β *
      ⟪(ψ:T.H), T.field (.strength ρ σ β) f χ⟫_ℂ else 0

def BilinearLaw (c : conserved T z y) (w : ℂ) : Prop :=
  ∀ (α : Fin 2) (u : Bool) (f : Test), HasCompactSupport (⇑f) →
    ∀ᶠ n in atTop, ∀ ψ χ : T.domain,
      ⟪(ψ:T.H),(δ ((direct c α).J standard n) (T.field (.bilinear u) f) 1 χ:T.H)⟫_ℂ =
        variation T w α u f ψ χ

lemma bilinear_dagger (T : QuantumTheory) (u : Bool) (f : Test) :
    dagger T (.bilinear u) f = T.field (.bilinear (!u)) (mirror f) := by
  unfold dagger
  rw [Finset.sum_eq_single (.bilinear (!u))]
  · cases u <;> simp [conjugation]
  · intro m _ hm
    cases u <;> cases m <;> simp [conjugation] at hm ⊢ <;> simp_all
  · simp

lemma compact_transformation (a : LimitPair W c Q S) {w : ℂ} (h : BilinearLaw c w)
    (α : Fin 2) (u : Bool) (f : Test) (hf : HasCompactSupport (⇑f)) (ψ χ : T.domain) :
    ⟪S α ψ,(T.field (.bilinear u) f χ:T.H)⟫_ℂ -
    ⟪(T.field (.bilinear (!u)) (mirror f) ψ:T.H),Q α χ⟫_ℂ = variation T w α u f ψ χ := by
  rw [a.adjoint]
  have he := field_adj W (.bilinear u) f
  rw [bilinear_dagger] at he
  have ht := (a.weak α (T.field (.bilinear u) f χ) standard ψ).sub
    (a.weak α χ standard (T.field (.bilinear (!u)) (mirror f) ψ))
  apply tendsto_nhds_unique _ (tendsto_const_nhds (x:=variation T w α u f ψ χ)
    (f:=atTop (α:=ℕ)))
  apply ht.congr'
  filter_upwards [h α u f hf] with n hn
  simpa only [δ,one_smul,LinearMap.sub_apply,Module.End.mul_apply,Submodule.coe_sub,
    inner_sub_right,he _ _] using hn ψ χ

theorem field_cuts (W : Kinematics T) (ht : Tempered T) (l : Paper.Field)
    (f : Test) (v : T.domain) :
    Tendsto (fun n => (T.field l (cut n f) v:T.H)) atTop (𝓝 (T.field l f v:T.H)) := by
  have he := ((graphEnergy W ht).bounded l).cut (field_smul W l) (field_sub W l) f
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    ((he.on_const v).norm.vanish fun _ => norm_nonneg _)

theorem variation_cuts (W : Kinematics T) (ht : Tempered T) (w : ℂ)
    (α : Fin 2) (u : Bool) (f : Test) (ψ χ : T.domain) :
    Tendsto (fun n => variation T w α u (cut n f) ψ χ) atTop (𝓝 (variation T w α u f ψ χ)) := by
  cases u
  · simp [variation]
  simp only [variation,if_true]
  apply Tendsto.const_mul
  iterate 3
    apply tendsto_finsetSum
    intro _ _
  exact ((tendsto_const_nhds (x:=(ψ:T.H))).inner (𝕜:=ℂ) (field_cuts W ht _ f χ)).const_mul _

theorem LimitPair.transformation (a : LimitPair W c Q S) (ht : Tempered T)
    {w : ℂ} (h : BilinearLaw c w) (α : Fin 2) (u : Bool) (f g : Test) (ψ χ : T.domain)
    (hg : ∀ x, g x = star (f x)) :
    ⟪(ψ:T.H),Q α (T.field (.bilinear u) f χ)⟫_ℂ -
      ⟪(T.field (.bilinear (!u)) g ψ:T.H),Q α χ⟫_ℂ =
      variation T w α u f ψ χ := by
  have he : g = mirror f := by ext x; exact hg x
  rw [he,← a.adjoint]
  have h₁ := (tendsto_const_nhds (x:=S α ψ)).inner (𝕜:=ℂ)
    (field_cuts W ht (.bilinear u) f χ)
  have h₂ := (field_cuts W ht (.bilinear (!u)) (mirror f) ψ).inner (𝕜:=ℂ)
    (tendsto_const_nhds (x:=Q α χ))
  refine tendsto_nhds_unique ((h₁.sub h₂).congr' ?_) (variation_cuts W ht w α u f ψ χ)
  refine Eventually.of_forall fun n => ?_
  have hf : HasCompactSupport (⇑(cut n f)) :=
    (isCompact_closedBall (0:X) _).of_isClosed_subset (isClosed_tsupport _) (cut_support n f)
  simpa only [mirror_cut] using compact_transformation a h α u (cut n f) hf ψ χ

end ChargeLimit.Physical

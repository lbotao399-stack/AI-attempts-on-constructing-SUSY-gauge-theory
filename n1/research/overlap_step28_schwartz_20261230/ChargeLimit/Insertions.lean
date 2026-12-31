import ChargeLimit.Total
import ChargeLimit.Transformation

/-! Only compact spectator words and finite radii enter here. No
uniformity in the spectators is required. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace Topology
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ} {c : conserved T z y}
  {J K : Current T} {k : Fin 4 → ℂ}

lemma OddForm.adjoint {F : Test → Op T} (h : OddForm T F) (W : Kinematics T) (f : Test) :
    ∃ B, Adj (F f) B := by
  induction h generalizing f with
  | zero => exact ⟨_,Adj.zero _⟩
  | field l _ => exact ⟨_,field_adj W _ _⟩
  | add _ _ ih ik =>
    obtain ⟨_,ha⟩ := ih f
    obtain ⟨_,hb⟩ := ik f
    exact ⟨_,ha.add hb⟩
  | smul z _ ih =>
    obtain ⟨_,ha⟩ := ih f
    exact ⟨_,ha.smul z⟩
  | conj _ ih => exact ih _

lemma adj_twice (W : Kinematics T) (J K : Current T) {A B : Op T} (h : Adj A B)
    (s : ℂ) (i j : ℕ) :
    ∃ E, Adj (twice (J.J standard) (K.J standard) i j A s) E := by
  have he (C : Current T) (n : ℕ) : ∃ L, Adj (C.J standard n) L :=
    (C.odd 3).adjoint W _
  obtain ⟨_,h₁⟩ := he J i
  obtain ⟨_,h₂⟩ := he K i
  obtain ⟨_,h₃⟩ := he J j
  obtain ⟨_,h₄⟩ := he K j
  obtain ⟨_,hi⟩ := h₁.action h s
  obtain ⟨_,hj⟩ := h₂.action h s
  obtain ⟨_,ha⟩ := h₃.action hj (-s)
  obtain ⟨_,hb⟩ := h₄.action hi (-s)
  exact ⟨_,ha.add hb⟩

def CompactClosure (V : Kinematics T) (J K : Current T) (k : Fin 4 → ℂ) : Prop :=
  ∀ (l : Paper.Field) (f : Test), HasCompactSupport (⇑f) →
    ∀ (u v : Word), CompactWord u → CompactWord v →
      ∀ᶠ i in atTop, ∀ᶠ j in atTop,
        ⟪(vec V u:T.H),(twice (J.J standard) (K.J standard) i j (T.field l f)
          (sign (parity l)) (vec V v):T.H)⟫_ℂ =
          drift k (T.field l f) (dagger T l f) (vec V u) (vec V v)

theorem CompactClosure.extend (D : WordCore W) (h : CompactClosure (kinBase W) J K k) :
    ClosureLaw J K k := by
  intro l f hf
  filter_upwards [fixed_twice (kinBase W) (fixed_field (kinBase W) J l f hf)
    (fixed_field (kinBase W) K l f hf)] with i hi
  filter_upwards [hi] with j hj
  obtain ⟨_,he⟩ := adj_twice (kinBase W) J K (field_adj (kinBase W) l f) (sign (parity l)) i j
  apply compact_drift D k he (tracks_field W l hf) (tracks_dagger W l hf)
  intro u v hu hv
  obtain ⟨i',hi',gi'⟩ := (hj.and (h l f hf u v hu hv)).exists
  obtain ⟨j',hj',gj'⟩ := (hi'.and gi').exists
  rw [hj']
  exact gj'

theorem ClosureLaw.compact {V : Kinematics T} (h : ClosureLaw J K k) :
    CompactClosure V J K k := by
  intro l f hf u v _ _
  filter_upwards [h l f hf] with i hi
  filter_upwards [hi] with j hj
  exact hj _ _

def varied (T : QuantumTheory) (w : ℂ) (α : Fin 2) (u : Bool) (f : Test) : Op T :=
  if u then w • ∑ ρ, ∑ σ, ∑ β,
    (diracGamma ρ * diracGamma σ) (Fin.castAdd 2 α) β • T.field (.strength ρ σ β) f else 0

lemma varied_inner (T : QuantumTheory) (w : ℂ) (α : Fin 2) (u : Bool) (f : Test)
    (ψ χ : T.domain) :
    ⟪(ψ:T.H),(varied T w α u f χ:T.H)⟫_ℂ = variation T w α u f ψ χ := by
  cases u
  · simp [varied,variation]
  simp only [varied,variation,if_true,LinearMap.smul_apply,LinearMap.sum_apply,
    Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right]

lemma varied_adjoint (V : Kinematics T) (w : ℂ) (α : Fin 2) (u : Bool) (f : Test) :
    ∃ B, Adj (varied T w α u f) B := by
  suffices h : OddForm T (varied T w α u) from h.adjoint V f
  cases u
  · exact .zero
  unfold varied
  simp only [if_true]
  apply OddForm.smul
  iterate 3
    apply OddForm.sum
    intro _ _
  exact .smul _ (.field _ rfl)

def CompactBilinear (V : Kinematics T) (c : conserved T z y) (w : ℂ) : Prop :=
  ∀ (α : Fin 2) (u : Bool) (f : Test), HasCompactSupport (⇑f) →
    ∀ (b d : Word), CompactWord b → CompactWord d →
      ∀ᶠ n in atTop,
        ⟪(vec V b:T.H),(δ ((direct c α).J standard n) (T.field (.bilinear u) f) 1
          (vec V d):T.H)⟫_ℂ = variation T w α u f (vec V b) (vec V d)

theorem CompactBilinear.extend (D : WordCore W) (h : CompactBilinear (kinBase W) c w) :
    BilinearLaw c w := by
  intro α u f hf
  have hs : Fixed (direct c α) (T.field (.bilinear u) f) 1 :=
    fixed_field (kinBase W) _ _ _ hf
  filter_upwards [hs] with n hn
  obtain ⟨_,he⟩ := (current_adj (kinBase W) z y 3 (Fin.castAdd 2 α) (standard n)).action
    (field_adj (kinBase W) (.bilinear u) f) 1
  obtain ⟨_,hg⟩ := varied_adjoint (kinBase W) w α u f
  have eq : δ ((direct c α).J standard n) (T.field (.bilinear u) f) 1 -
      varied T w α u f = 0 := by
    apply compact_operator D (he.sub hg)
    intro b d hb hd
    obtain ⟨j,hj,gj⟩ := (hn.and (h α u f hf b d hb hd)).exists
    erw [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,varied_inner,hj,gj,sub_self]
  intro ψ χ
  rw [sub_eq_zero.mp eq,varied_inner]

theorem BilinearLaw.compact {V : Kinematics T} (h : BilinearLaw c w) :
    CompactBilinear V c w := by
  intro α u f hf b d _ _
  filter_upwards [h α u f hf] with i hi
  exact hi _ _

end ChargeLimit.Physical

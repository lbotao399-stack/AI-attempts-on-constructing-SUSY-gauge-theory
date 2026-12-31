import ChargeLimit.Invariance
import ChargeLimit.CompactTests

/-! If the supercurrent acts trivially on the two bilinears, their
vacuum vectors are translation invariant. This argument needs only
the mixed action on these insertions. It does not require vacuum
annihilation, the pure action, or the existence of charges. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory} {z y : ℂ} {c : conserved T z y}

lemma adjoint_zero {J K A B : Op T} (h : Adj J K) (g : Adj A B)
    (he : δ J B 1 = 0) : δ K A 1 = 0 := by
  simp only [δ,one_smul,sub_eq_zero] at *
  have ha := h.mul g.symm
  rw [he] at ha
  exact (g.symm.mul h).unique ha

lemma BilinearLaw.trivial (h : BilinearLaw c 0) (α : Fin 2) (b : Bool)
    {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, δ ((direct c α).J standard n) (T.field (.bilinear b) f) 1 = 0 := by
  filter_upwards [h α b f hf] with n he
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply (inner_self_eq_zero (𝕜:=ℂ)).mp
  have hh := he (δ ((direct c α).J standard n) (T.field (.bilinear b) f) 1 v) v
  simpa [variation] using hh

lemma BilinearLaw.trivial_star (V : Kinematics T) (h : BilinearLaw c 0)
    (α : Fin 2) (b : Bool) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∀ᶠ n in atTop, δ ((opposite V c α).J standard n) (T.field (.bilinear b) f) 1 = 0 := by
  have hm : HasCompactSupport (⇑(mirror f)) := by
    change IsCompact (tsupport (mirror f))
    rwa [mirror_support]
  have he := field_adj V (.bilinear b) f
  rw [bilinear_dagger] at he
  filter_upwards [h.trivial α (!b) hm] with n hn
  have ha : Adj ((direct c α).J standard n) ((opposite V c α).J standard n) :=
    current_adj V z y 3 (Fin.castAdd 2 α) (standard n)
  exact adjoint_zero ha he hn

lemma DoubleAction.zero_drift {J K : Current T} {A B : Op T} {k : Fin 4 → ℂ}
    (h : DoubleAction J K k A B 1)
    (hJ : ∀ᶠ n in atTop, δ (J.J standard n) A 1 = 0)
    (hK : ∀ᶠ n in atTop, δ (K.J standard n) A 1 = 0)
    (u v : T.domain) : drift k A B u v = 0 := by
  obtain ⟨i,hi,h₁,h₂⟩ := (h.and (hJ.and hK)).exists
  obtain ⟨j,hj⟩ := hi.exists
  rw [← hj u v,twice,h₁,h₂]
  simp [δ]

theorem no_motion (W : IsWightman T) (h : BilinearLaw c 0)
    (hm : ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) (mixedWeight α β))
    (b : Bool) {f : Test} (hf : HasCompactSupport (⇑f)) :
    ∃ z : ℂ, (T.field (.bilinear b) f (vacuum (kin W)):T.H) = z • T.vacuum := by
  apply vacuum_of_mixed_zero W
  intro α β u
  rw [← drift_vacuum (base W) _ _ (dagger T (.bilinear b) f)]
  have ha := hm α β (.bilinear b) f hf
  exact DoubleAction.zero_drift ha (h.trivial α b hf) (h.trivial_star (kin W) β b hf) _ _

end ChargeLimit.Physical

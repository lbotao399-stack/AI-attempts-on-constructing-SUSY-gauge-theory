import ChargeLimit.ProbeCore
import ChargeLimit.Rigidity

/-! Deriving conservation, the bilinear action and the mixed action
from the countable tests. The momentum weight is allowed to be zero,
as happens at infinity in a sequence of coefficient fits. -/
noncomputable section
open Paper
namespace ChargeLimit.Physical.TestFamily
open CoreDomain
variable (B : TestFamily) {T : QuantumTheory} {W : IsWightman T} {z y w : ℂ}
    {k : Fin 2 → Fin 2 → Fin 4 → ℂ}

private lemma double_on_words (V : Kinematics T) (J K : Current T) (p : Fin 4 → ℂ)
    (h : DoubleTest V (J.J standard) (K.J standard) p) : CompactClosure V J K p := h

theorem laws (D : WordDomain W) (h : ∀ p, B.Checks (kin W) z y w k p) :
    ∃ c : conserved T z y, BilinearLaw c w ∧
      ∀ α β, ClosureLaw (direct c α) (opposite (kin W) c β) (k α β) := by
  let c := (divergence_iff D).mp (B.divergence (W:=W) h)
  refine ⟨c,CompactBilinear.extend D ((single_eq (kin W) c w).mpr
    ((finite_single_iff _ c _).mp (B.single (W:=W) h))),?_⟩
  intro α β
  have hd := B.double W (direct c α) (opposite (kin W) c β) (k α β)
    (fun p => (h p).mixed α β)
  have hc := double_on_words (kin W) (direct c α) (opposite (kin W) c β) (k α β)
    ((finite_double_iff (kin W) (direct c α) (opposite (kin W) c β) (k α β)).mp hd)
  exact CompactClosure.extend (W:=base W) D hc

theorem automatic (W : IsWightman T) (hi : Interacting T)
    (h : ∀ p, B.Pass (kin W) z y w p) : w ≠ 0 := by
  let M := wightman (kin W) W
  have ha (p : B.Probe) : B.Pass (kin M) z y w p := (B.pass_on_core _ _ z y w p).mpr (h p)
  obtain ⟨c,hb,hm⟩ := B.laws (W:=M) (word_domain (kin W) (base W)) ha
  exact forced_normalization M (connected_of_interacting _ (interacting _ hi)) hb hm

theorem checks_iff (W : IsWightman T) (hi : Interacting T) :
    WardData (kin W) z y w ↔ Cells.trace (kin W) z y = 0 ∧ ∀ p, B.Pass (kin W) z y w p := by
  rw [B.all_tests W z y w]
  exact ⟨And.right,fun h => ⟨B.automatic W hi h.2,h⟩⟩

end ChargeLimit.Physical.TestFamily

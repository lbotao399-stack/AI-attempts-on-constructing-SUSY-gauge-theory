import SelectedSector.PlaneClassification

/-! The classical unit action is ⟨d₁B, H d₁B⟩/2. Its ordinary
zero-momentum symbol H is the identity before the explicit half.
The matter array contains the color metric without that half. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000


def unitSymbol (H : (Fin 4 → Fin 4) → ℝ) : Prop :=
  ∀ w : Fin 4 → Fin 4, w 0 < w 1 → w 2 < w 3 →
    H w = if w 0 = w 2 ∧ w 1 = w 3 then 1 else 0

def removed (M H : (Fin 4 → Fin 4) → ℝ) (u : ℝ) : Prop :=
  ∀ w : Fin 4 → Fin 4, w 0 < w 1 → w 2 < w 3 → M w - u * (H w / 2) = 0

variable {M H : (Fin 4 → Fin 4) → ℝ} {u : ℝ}

theorem unitSymbol.anchor (hh : unitSymbol H) :
    M ![0,1,0,1] - u * (H ![0,1,0,1] / 2) = 0 ↔ u = 2 * M ![0,1,0,1] := by
  have he := hh ![0,1,0,1] (by decide) (by decide)
  rw [if_pos (by decide)] at he
  rw [he]
  constructor <;> intro h <;> linarith

theorem properMoment.removed_iff (hm : properMoment M) (hh : unitSymbol H) :
    removed M H u ↔ u = 2 * M ![0,1,0,1] ∧ M id = 0 := by
  constructor
  · intro h
    refine ⟨hh.anchor.mp (h ![0,1,0,1] (by decide) (by decide)),?_⟩
    have e := h id (by decide) (by decide)
    rw [hh id (by decide) (by decide), if_neg (by decide)] at e
    simpa using e
  · rintro ⟨hu,hz⟩ w hi hj
    rw [hm.classify w hi hj,hz,hh w hi hj,hu]
    split_ifs <;> ring

theorem properMoment.unique_removal (hm : properMoment M) (hf : reflectedMoment M)
    (hh : unitSymbol H) :
    removed M H u ↔ u = 2 * M ![0,1,0,1] := by
  have he := hf 0 id
  simp only [id_eq,flip_product] at he
  norm_num at he
  rw [hm.removed_iff hh, and_iff_left (show M id = 0 by linarith)]

theorem volumePair.no_removal (hh : unitSymbol H) (u : ℝ) : ¬ removed volumePair H u := by
  intro h
  have e := ((volumePair.proper.removed_iff hh).mp h).2
  rw [volumePair.normal] at e
  exact one_ne_zero e

#print axioms XuGap.SelectedSector.unitSymbol
#print axioms XuGap.SelectedSector.removed
#print axioms XuGap.SelectedSector.unitSymbol.anchor
#print axioms XuGap.SelectedSector.properMoment.removed_iff
#print axioms XuGap.SelectedSector.properMoment.unique_removal
#print axioms XuGap.SelectedSector.volumePair.no_removal
end XuGap.SelectedSector

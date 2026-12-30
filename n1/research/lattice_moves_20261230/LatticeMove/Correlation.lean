import LatticeMove.Smear

/-!
# Translations of the correlation functions

`Renormalization.corr` subtracts from each field its own mean value. It is invariant under every lattice translation that
keeps the supports inside the period box. No hypothesis on the coupling, the mass or the vacuum integral is used.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap GoT
noncomputable section
namespace LatticeMove

variable {tr : Trajectory}

/-- The mean value of one field. -/
theorem mean_translate (R : Renormalization tr) (i N : ℕ) (V : Label) (d : Fin 4 → ℤ) {f g : Test}
    (h : ∀ x, g x = f (x - latticeVec tr N d)) (hf : InBox tr i f) (hg : InBox tr i g) (β m : ℝ) :
    expect β m (R.smear i N V g) = expect β m (R.smear i N V f) := by
  rw [← (translate d).expect_move β m (R.smear i N V f)]
  congr 1
  funext U
  exact smear_translate R i N V d h hf hg U

/-- **Correlation functions are invariant under lattice translations.** -/
theorem corr_translate (R : Renormalization tr) (i N : ℕ) {k : ℕ} (V : Fin k → Label) (d : Fin 4 → ℤ) {f g : Fin k → Test}
    (h : ∀ j x, g j x = f j (x - latticeVec tr N d)) (hf : ∀ j, InBox tr i (f j)) (hg : ∀ j, InBox tr i (g j)) :
    R.corr i N V g = R.corr i N V f := by
  unfold Renormalization.corr
  conv_rhs => rw [← (translate d).expect_move]
  congr 1
  funext U
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, Renormalization.field, map_sub, AlgHom.commutes,
    smear_translate R i N (V j) d (h j) (hf j) (hg j) U, mean_translate R i N (V j) d (h j) (hf j) (hg j)]

end LatticeMove

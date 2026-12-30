import LatticeDag.SameLimit
import LatticeMove.ReflectSmear

/-!
# The leaf `ReflectedIntegral`

It holds on every finite lattice, for every coupling and mass. No bound and no property of the vacuum integral is used.
-/

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag LatticeDag.Symmetry LatticeDag.OneMap
noncomputable section
namespace LatticeMove

variable {tr : Trajectory}

theorem smear_frefl (i N : ℕ) (μ : Fin 4) (F : Fam) {f g : GoT.Test}
    (h : ∀ x, g x = star (f (BoundsSplit.flip (μ + 1) x))) (hf : InBox tr i f) :
    OneMap.smear tr i N (frefl μ F) g = mirO μ (OneMap.smear tr i N F f) := by
  funext U
  exact smear_refl i N μ (G := F i N) (G' := frefl μ F i N) (fun γ => rfl) h hf U

theorem field_frefl (i N : ℕ) (μ : Fin 4) (F : Fam) {f g : GoT.Test}
    (h : ∀ x, g x = star (f (BoundsSplit.flip (μ + 1) x))) (hf : InBox tr i f) :
    OneMap.field tr i N (frefl μ F) g = mirO μ (OneMap.field tr i N F f) := by
  rw [field_eq, field_eq, smear_frefl i N μ F h hf, expect_mir]
  funext U
  simp only [Pi.sub_apply, mirO, map_sub, mir_scalar]

theorem ofFn_rev {α : Type*} {k : ℕ} (g : Fin k → α) : (List.ofFn g).reverse = List.ofFn fun j => g j.rev := by
  refine List.ext_getElem (by simp) fun a h1 h2 => ?_
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  congr 1
  ext
  simp only [List.length_ofFn, Fin.rev]
  omega

/-- The mirror image of a product, in the opposite order. -/
theorem expect_word_mir {n : ℕ} [NeZero n] (μ : Fin 4) (β m : ℝ) {k : ℕ} (O : Fin k → Config n → Obs n) :
    expect β m (fun U => (List.ofFn fun j => mirO μ (O j.rev) U).prod) =
      star (expect β m fun U => (List.ofFn fun j => O j U).prod) := by
  rw [← expect_mir μ]
  congr 1
  funext U
  simp only [mirO, mir_prod, ofFn_rev, List.map_ofFn]
  rfl

/-- **Products of fields without any subtraction.** For one field this is the reflection rule of the mean value. -/
theorem words_frefl (μ : Fin 4) (i N k : ℕ) (F : Fin k → Fam) (f f' : Fin k → GoT.Test)
    (h : ∀ j x, f' j x = star (f j (BoundsSplit.flip (μ + 1) x))) (hf : ∀ j, InBox tr i (f j)) (β m : ℝ) :
    expect β m (fun U => (List.ofFn fun j : Fin k => OneMap.smear tr i N (frefl μ (F j.rev)) (f' j.rev) U).prod) =
      star (expect β m fun U => (List.ofFn fun j => OneMap.smear tr i N (F j) (f j) U).prod) := by
  rw [← expect_word_mir μ]
  simp only [fun j => smear_frefl i N μ (F j) (h j) (hf j)]

/-- The mean value of a reflected field. -/
theorem mean_frefl (i N : ℕ) (μ : Fin 4) (F : Fam) {f g : GoT.Test}
    (h : ∀ x, g x = star (f (BoundsSplit.flip (μ + 1) x))) (hf : InBox tr i f) (β m : ℝ) :
    expect β m (OneMap.smear tr i N (frefl μ F) g) = star (expect β m (OneMap.smear tr i N F f)) := by
  rw [smear_frefl i N μ F h hf, expect_mir]

/-- **The leaf.** -/
theorem reflectedIntegral (tr : Trajectory) : ReflectedIntegral tr := by
  intro μ i N k F f f' h hf
  unfold OneMap.corr
  rw [← expect_word_mir μ]
  simp only [fun j => field_frefl i N μ (F j) (h j) (hf j)]

end LatticeMove

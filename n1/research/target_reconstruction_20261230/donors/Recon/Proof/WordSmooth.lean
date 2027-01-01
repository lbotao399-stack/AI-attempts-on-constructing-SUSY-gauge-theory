import Recon.Proof.NearShift
import Recon.Proof.PointKernels
import Recon.Proof.WordHeat
import Recon.Stmt.Forms

/-! # The node `WordSmooth`: a word at positive times is a moved word at positive times, so its vector is `e^{-δH}` of another one -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- The supports of a word at positive times have a positive distance from time zero. -/
theorem positive_gap {F : Wd Label} (h : ∀ p ∈ F, HasCompactSupport p.2) (h' : ∀ p ∈ F, ∀ x ∈ tsupport p.2, 0 < x 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ F, ∀ x ∈ tsupport p.2, δ < x 0 := by
  induction F with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons p F ih =>
    obtain ⟨δ, d, hδ⟩ := ih (fun q hq => h q (.tail _ hq)) fun q hq => h' q (.tail _ hq)
    have : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ tsupport p.2, η < x 0 := by
      obtain e | ne := (tsupport p.2).eq_empty_or_nonempty
      · exact ⟨1, one_pos, by simp [e]⟩
      obtain ⟨m, hm, l⟩ := (h p (.head _)).exists_isMinOn ne (f := fun x : E4 => x 0) (by fun_prop)
      have := h' p (.head _) m hm
      exact ⟨m 0 / 2, by linarith, fun x hx => by have : m 0 ≤ x 0 := l hx; linarith⟩
    obtain ⟨η, e, hη⟩ := this
    refine ⟨min δ η, lt_min d e, fun q hq x hx => ?_⟩
    obtain rfl | hq := List.mem_cons.1 hq
    · exact (min_le_right _ _).trans_lt (hη x hx)
    · exact (min_le_left _ _).trans_lt (hδ q hq x hx)

/-- A word at positive times is `F₀` moved by some `δ > 0`, with `F₀` at positive times. -/
theorem exists_earlier {F : Wd Label} (h : Positive F) : ∃ δ : ℝ, 0 < δ ∧ ∃ F₀, Positive F₀ ∧ Moved (δ • e0) F₀ F := by
  obtain ⟨δ, d, hδ⟩ := positive_gap h.1.1 h.2
  refine ⟨δ, d, Near.shw (-(δ • e0)) F, ⟨Near.shw_ordered h.1, fun p hp x hx => ?_⟩, Near.shw_back _ _⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := hδ q hq _ (Near.sh_support hx)
  simp [e0] at this
  linarith

theorem wordSmooth : WordSmooth Label := by
  intro S G o ax K U ac sp F pF
  obtain ⟨κ, hκ, _⟩ := pointKernels
  obtain ⟨δ, d, F₀, p, m⟩ := exists_earlier pF
  rw [wordHeat S G o ax K U ac sp κ hκ δ d F₀ F p m]
  exact Band.smear_mem_smooth U _ _

end Recon

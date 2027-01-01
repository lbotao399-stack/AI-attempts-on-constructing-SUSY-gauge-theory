import Recon.Proof.MotionVars
import Recon.Stmt.PoincareParts

/-! # The node `OrbitGram`, from `LetterSmooth`

The scalar product of two moved words is a correlation function of moved letters.
The motion of each letter is a smooth function of the two motions. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex Matrix GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

namespace Recon

namespace Motion


open WordSpaceForm

/-- The reflected motion, for all matrices. -/
def rm (m : Mot) : Mot := (fun a b => conj (m.2.1 a b), fun a b => conj (m.1 a b), FieldNodes.flip m.2.2)

theorem rm_smooth : ContDiff ℝ ∞ rm := by
  refine ContDiff.prodMk ?_ (ContDiff.prodMk ?_ ?_)
  · exact contDiff_pi.2 fun a => contDiff_pi.2 fun b =>
      conjCLE.contDiff.comp ((contDiff_apply_apply ℝ ℂ a b).comp (contDiff_fst.comp contDiff_snd))
  · exact contDiff_pi.2 fun a => contDiff_pi.2 fun b => conjCLE.contDiff.comp ((contDiff_apply_apply ℝ ℂ a b).comp contDiff_fst)
  · exact flipL.contDiff.comp (contDiff_snd.comp contDiff_snd)

/-- The motions of the letters. -/
def letters (k n : ℕ) (p : Mot × Mot) (j : Fin n) : Mot := two k (rm p.1) p.2 j

theorem letters_smooth (k n : ℕ) : ContDiff ℝ ∞ (letters k n) := by
  refine contDiff_pi.2 fun j => ?_
  by_cases c : j.val < k
  · simpa only [letters, two, if_pos c] using! rm_smooth.comp contDiff_fst
  · simpa only [letters, two, if_neg c] using contDiff_snd

end Motion

open WordSpaceForm Motion

/-- **The node `OrbitGram`.** -/
theorem orbitGram_of (hL : LetterSmooth Label) : OrbitGram Label := by
  intro S G o ax K L F pL pF
  obtain ⟨Φ, h⟩ := hL S G o ax _ (fun j => ((rw' o L ++ F).get j).1) (fun j => ((rw' o L ++ F).get j).2) (timeOrdered (ordered_append o pL pF)).1
  refine ⟨fun p => Φ (letters L.length _ p), fun A B A' B' y y' L' F' uA uB uA' uB' r r' pL' pF' => ?_⟩
  obtain ⟨f', t, e, i⟩ := gram_letters ax K r r' pL' pF'
  let m (j : Fin (rw' o L ++ F).length) : Mv := two L.length (cj B, cj A, FieldNodes.flip y) (A', B', y') j
  have u (j) : (m j).1.1 ∈ unitaryGroup (Fin 2) ℂ ∧ (m j).2.1.1 ∈ unitaryGroup (Fin 2) ℂ := by
    by_cases c : j.val < L.length
    · rw [show m j = (cj B, cj A, FieldNodes.flip y) from if_pos c]; exact ⟨cj_mem uB, cj_mem uA⟩
    · rw [show m j = (A', B', y') from if_neg c]; exact ⟨uA', uB'⟩
  have q : (fun j => mot (m j).1 (m j).2.1 (m j).2.2) = letters L.length _ (mot A B y, mot A' B' y') := by
    funext j
    by_cases c : j.val < L.length
    · rw [show m j = (cj B, cj A, FieldNodes.flip y) from if_pos c, letters, two, if_pos c]; rfl
    · rw [show m j = (A', B', y') from if_neg c, letters, two, if_neg c]
  obtain ⟨s, v⟩ := h (fun j => (m j).1) (fun j => (m j).2.1) (fun j => (m j).2.2) f' u e t
  rw [q] at s v
  exact ⟨s.comp _ (letters_smooth _ _).contDiffAt, i.trans v⟩

end Recon

import LoRawClaim
import GoT.Lib.Move

/-!
# A forward translation gives the required change of center
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm
namespace LorentzRaw
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {a : ℂ}

theorem forward (m : Motions P) (h : Positive P w) (p : 0 ≤ a.re) :
    Positive P (P.shift a w) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := m.shift_foot _ _ hz
  rw [Complex.add_re]
  exact add_pos_of_nonneg_of_pos p (h _ hx)

theorem unchanged (m : Motions P) (f : Functional P K) (h : Positive P w) :
    K 0 (P.val w) = P.val w := by
  have e := f.translate _ 0 h le_rfl
  have z : (EuclideanSpace.single 3 (0:ℝ) : E4) = 0 := by
    ext i
    simp [EuclideanSpace.single_apply]
  rw [m.shift_zero,Complex.zero_im,Complex.zero_re,z,Move.trans_zero] at e
  exact e.symm

theorem translate (m : Motions P) (f : Functional P K) (h : Positive P w) (p : 0 ≤ a.re) :
    Recenter T K (P.val w) (P.val (P.shift a w)) := by
  refine ⟨-EuclideanSpace.single 3 a.im,a.re,0,p,le_rfl,?_⟩
  rw [unchanged m f (forward m h p),f.translate _ _ h p,← T.U.trans_add,neg_add_cancel,
    Move.trans_zero]

#print axioms LorentzRaw.forward
#print axioms LorentzRaw.unchanged
#print axioms LorentzRaw.translate
end LorentzRaw

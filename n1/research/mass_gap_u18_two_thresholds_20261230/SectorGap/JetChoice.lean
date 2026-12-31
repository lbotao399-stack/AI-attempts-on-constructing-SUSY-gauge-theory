import SectorGap.JetClassical
import SectorGap.JetSymmetry
import SectorGap.JetRen
import LatticeDag.Xi
import SectorGap.JetSmall
import SectorGap.JetMinimum

/-!
# A symmetric lift which fixes the plus insertion

The lift commutes with every color rotation. It fixes the full
bare chiral bilinear in the free algebra, before taking a quotient
or evaluating in a Grassmann algebra.
-/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry XuGap.ActualFiniteSU2OverlapU01
namespace SectorGap.LocalOrder.Jets

theorem stable_turn (u : SU2) : Stable (turn u).toLinearMap := by
  have a : LetterAction (turn u).toLinearMap false (Equiv.refl _) := by
    refine ⟨map_one (turn u),map_mul (turn u),fun p => ?_⟩
    rw [AlgHom.toLinearMap_apply,Wick.turned]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (extent_atom ?_)
    simp [mark,rename]
  exact a.stable (color_rows u) (fun z => rfl) (fun _ h => turn_zero u h)

theorem best_turn (u : SU2) (P : Raw) : best (turn u P) = turn u (best P) :=
  (stable_turn u).commute P

def symmetric : Reduction :=
  ⟨best,fun l => (best_word l).inside,best_turn,best_class⟩

variable {tr : Trajectory} (R : Renormalization tr)

def adjust := symmetric.renormalize R

theorem adjust_apply (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (adjust R).ren i N V γ = best (R.ren i N V γ) := rfl

theorem adjust_fixed (i N : ℕ) (V : Label) (γ : List (Fin 4))
    (h : R.ren i N V γ ∈ Wick.groupedSpace) :
    (adjust R).ren i N V γ = R.ren i N V γ := best_fixed h

theorem adjust_twice : adjust (adjust R) = adjust R := by
  suffices e : (adjust (adjust R)).ren = (adjust R).ren by
    generalize adjust (adjust R) = A at e ⊢
    generalize adjust R = B at e ⊢
    cases A
    cases B
    congr
  funext i N
  apply LinearMap.ext
  intro V
  exact Finsupp.ext fun γ => adjust_fixed _ i N V γ (symmetric.all_rows R i N V γ)

theorem adjust_plus (i N : ℕ) (V : Label) (c : ℂ)
    (h : R.ren i N V = Finsupp.single [] (c • plusRaw)) :
    (adjust R).ren i N V = Finsupp.single [] (c • plusRaw) := by
  apply Finsupp.ext
  intro γ
  rw [adjust_apply,h,Finsupp.single_apply]
  split <;> simp [best_plus]

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.stable_turn
#print axioms SectorGap.LocalOrder.Jets.best_turn
#print axioms SectorGap.LocalOrder.Jets.adjust_fixed
#print axioms SectorGap.LocalOrder.Jets.adjust_twice
#print axioms SectorGap.LocalOrder.Jets.adjust_plus

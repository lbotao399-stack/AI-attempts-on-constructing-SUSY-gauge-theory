import SeaRoster.Slots

/-! The same bijections move labels, weights and row values. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
def endEquiv (k : ℕ) (α : Type*) : (Fin (k+2) → α) ≃ α × α × (Fin k → α) where
  toFun p := (tip p,nextToLast p,take p)
  invFun l := extend l.2.2 l.2.1 l.1
  left_inv := join
  right_inv := by
    rintro ⟨v,u,f⟩
    simp only [take_extend,next_extend,tip_extend]

def moveEquiv (i : Fin k) (α : Type*) : (Fin (k+2) → α) ≃ α × α × (Fin k → α) where
  toFun p := (tip p,take p i,bump p i)
  invFun l := extend (Function.update l.2.2 i l.2.1) (l.2.2 i) l.1
  left_inv := by
    intro p
    simp only [bump,swap_at,Function.update_self,join]
  right_inv := by
    rintro ⟨v,u,f⟩
    simp only [bump,take_extend,next_extend,tip_extend,Function.update_self,swap_at]

theorem rotate_product {M : Type*} [CommMonoid M]
    (w : α → M) (p : Fin (k+2) → α) :
    ∏ j, w (p j) = w (tip p) * w (nextToLast p) * ∏ j, w (take p j) := by
  rw [Fin.prod_univ_add,Fin.prod_univ_two]
  unfold tip nextToLast take
  ac_rfl

theorem move_product {M : Type*} [CommMonoid M]
    (w : α → M) (p : Fin (k+2) → α) (i : Fin k) :
    ∏ j, w (p j) = w (tip p) * w (take p i) * ∏ j, w (bump p i j) := by
  rw [rotate_product w p]
  have h : (fun j => w (bump p i j)) =
      Function.update (fun j => w (take p j)) i (w (nextToLast p)) := by
    funext j
    by_cases e : j = i
    · subst j
      simp only [bump,Function.update_self]
    simp [bump,Function.update_of_ne e]
  rw [h,Finset.prod_update_of_mem (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => w (take p j)) (Finset.mem_univ i)]
  rw [Finset.sdiff_singleton_eq_erase]
  ac_rfl

#print axioms XuGap.SeaRoster.endEquiv
#print axioms XuGap.SeaRoster.moveEquiv
#print axioms XuGap.SeaRoster.rotate_product
#print axioms XuGap.SeaRoster.move_product

end XuGap.SeaRoster

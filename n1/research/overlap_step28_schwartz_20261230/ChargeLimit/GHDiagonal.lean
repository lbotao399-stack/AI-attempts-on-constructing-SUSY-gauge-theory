import ChargeLimit.GHBlocks

/-! Rectangular block arithmetic and the determinant with the momentum index first. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Holonomy

open Matrix
open Annulus (axis index boxes)
open Infrared (z)
open Screening (mesh mesh_pos)
open FiniteDet (momentum slot)
variable {N : ℕ+} {i j a b m n : Fin 4} {c : Root} {r h t s l μ : ℝ} {u v w : Space}
open Complex (I)
open RealWave (R W G Q link corners energy)
variable {p q : Fin 4} {x y : ℂ}
open Screening (Sites)
open FiniteDet (coeff)
variable {M A B D : Type} [DecidableEq M]

lemma diag_mul [Fintype M] [Fintype B] (X : M → Mat A B) (Y : M → Mat B D) :
    diag X * diag Y = diag (fun k => X k * Y k) :=
  FiniteDet.slot_mul (Equiv.refl M) (Equiv.refl M) X Y

lemma diag_add (X Y : M → Mat A B) :
    diag X + diag Y = diag (fun k => X k + Y k) := FiniteDet.slot_add _ X Y

lemma diag_scale (x : ℂ) (X : M → Mat A B) :
    x • diag X = diag (fun k => x • X k) := by
  ext a b
  simp [diag,slot,mul_ite]

lemma diag_adj (X : M → Mat A B) :
    (diag X)ᴴ = diag (fun k => (X k)ᴴ) := FiniteDet.slot_adj (Equiv.refl M) X

lemma diag_one [DecidableEq A] : diag (fun _ : M => (1 : Mat A A)) = 1 :=
  FiniteDet.slot_one

lemma diag_copies (X : M → Mat Sc Sc) :
    FiniteDet.copies (diag X) = diag (fun k => X k () () • (1:Mat Pol Pol)) :=
  FiniteDet.copies_slot _ X

lemma diag_det [Fintype A] [DecidableEq A] [Fintype M] (X : M → Mat A A) :
    (diag X).det = ∏ k, (X k).det := by
  have he : diag X =
      (blockDiagonal X).submatrix (Equiv.prodComm M A) (Equiv.prodComm M A) := by
    ext ⟨a,i⟩ ⟨b,j⟩
    by_cases e : a = b <;> simp [diag,slot,e,blockDiagonal_apply]
  rw [he,det_submatrix_equiv_self,det_blockDiagonal]

end ChargeLimit.VectorLoop.Holonomy

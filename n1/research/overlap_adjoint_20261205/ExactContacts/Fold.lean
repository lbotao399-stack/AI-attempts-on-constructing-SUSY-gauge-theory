import ExactContacts.CoverGeometry
import ExactContacts.Order
import XuGap.ActualU1AdjointAlgebraU01

/-!
# The bilinear form pulled back by the actual magnetic descent

On different sheets of one site the form can be nonzero. On one sheet
the charge matrix is unchanged by the real adjoint color rotation.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open LatticeDag.Ordered
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def color (i : Slot (2*n)) (b : Fin 3) : ℂ :=
  (adjColor (Magnetic.twist i.1) i.2.2 b : ℂ)

def below (i : Slot (2*n)) (b : Fin 3) : Slot n :=
  (Magnetic.fold i.1,i.2.1,b)

def pairing (i j : Slot (2*n)) : ℂ :=
  ∑ b, color j b * contract (charge (n := n)) (color i) (below i) (below j b)

theorem descent (P : Obs (2*n)) :
    order (Magnetic.down P) =
      Magnetic.down (wick (fun _ => true) pairing P) := by
  rw [original_map]
  exact (form_substitution (o := fun _ => true) (p := fun _ => true)
    (B := pairing) (D := charge (n := n)) (φ := Magnetic.down) color below
    (fun _ _ => rfl) (fun i => by rw [Magnetic.down,FreeAlgebra.lift_ι_apply]; rfl)
    (fun _ _ => rfl)).wick_map P

theorem off {i j : Slot (2*n)} (h : Magnetic.fold i.1 ≠ Magnetic.fold j.1) :
    pairing i j = 0 := by
  simp [pairing,contract_apply,charge,liftSpin,below,h]

theorem inner (u : SU2) (i j : Fin 3) :
    (∑ b, (adjColor u j b : ℂ) * (adjColor u i b : ℂ)) = if i = j then 1 else 0 := by
  have t := congrArg (fun M => M j i) (adjoint_unitaryR u)
  simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.star_apply,adMatrix,eq_comm] using t

theorem same {i j : Slot (2*n)} (h : i.1 = j.1) : pairing i j = charge i j := by
  have e (b : Fin 3) :
      contract (charge (n := n)) (color i) (below i) (below j b) =
        color i b * chargeSpin i.2.1 j.2.1 := by
    simp [contract_apply,charge,liftSpin,below,h]
  simp only [pairing,e,← mul_assoc,← Finset.sum_mul]
  unfold color
  rw [h,inner]
  simp [charge,liftSpin,h,ite_mul]

end ExactContacts.Cover

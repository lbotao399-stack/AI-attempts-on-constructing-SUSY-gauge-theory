import PairedWords.HighBasis
import PairedWords.Patch

/-! Project away all generators in the lower half. This map fixes every upper-half local polynomial. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}

def upper (a : Fin 4) : Set (Site n) := {x | ¬low a x}

def crop (a : Fin 4) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => if low a i.1 then 0 else FreeAlgebra.ι ℂ i

omit [NeZero n] in
theorem crop_slot (i : Slot n) :
    crop a (FreeAlgebra.ι ℂ i) = if low a i.1 then 0 else FreeAlgebra.ι ℂ i :=
  FreeAlgebra.lift_ι_apply _ _

theorem crop_inside (a : Fin 4) (X : Obs n) : crop a X ∈ localized (upper a) := by
  induction X using FreeAlgebra.induction with
  | grade0 z => rw [AlgHom.commutes]; exact local_scalar _ _
  | grade1 i =>
    rw [crop_slot]
    split
    · exact Submodule.zero_mem _
    · exact local_slot (by assumption)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul]; exact local_product hx hy

theorem crop_mon {l : List (Slot n)} (hl : confined (upper a) l) : crop a (mon l) = mon l := by
  induction l with
  | nil => simp [mon_nil]
  | cons i l ih =>
    have h : ¬low a i.1 := hl i (by simp)
    rw [mon_cons,map_mul,crop_slot,if_neg h,ih (fun j hj => hl j (by simp [hj]))]

theorem crop_eq {X : Obs n} (hx : X ∈ localized (upper a)) : crop a X = X := by
  induction hx using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨l,hl,rfl⟩ := hp
    exact crop_mon hl
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,hx]

#print axioms PairedWords.upper
#print axioms PairedWords.crop
#print axioms PairedWords.crop_slot
#print axioms PairedWords.crop_inside
#print axioms PairedWords.crop_mon
#print axioms PairedWords.crop_eq

end PairedWords
end

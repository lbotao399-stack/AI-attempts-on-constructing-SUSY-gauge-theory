import NetFrames
import NetSquare
import NetTests
import XuGap.ActualStationaryCompleteRepairRead944

/-!
# A common record in the original complete gauge and repair read
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {V : Type} {O W : V → V → SU2} {z : V → ZMod 2}
open scoped Classical
variable {C : ℕ}
open MeasureTheory
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualStationaryCompleteRepairRead944

theorem frame_cov (C : ℕ) (L : List (Piece V)) (A : V → V → SU2) (g h : V → SU2) :
    restored C L (g*h⁻¹) (gauge h A) = gauge h (restored C L g A) := by
  have e : gauge (g*h⁻¹) (gauge h A) = gauge g A := by
    funext x y
    simp only [gauge,Pi.mul_apply,Pi.inv_apply]
    group
  unfold restored
  rw [e]
  funext x y
  simp only [gauge,Pi.mul_apply,Pi.inv_apply]
  group

theorem rectangular_deck {n : ℕ} (h : 0 < n) (c : 0 < C)
    (L : List (Piece V)) (g : V → SU2) (A : V → V → SU2) (p : V → Shift) (l : Shift)
    (pos : ∀ B ∈ L, rectangular p B)
    (ok : let X := gauge (lifted g (crossingNumber p n)) A
          eligible C X X L) :
    let g' := lifted g (crossingNumber (fun x => p x + (n:ℤ) • l) n)
    let A' := conjugated l A
    eligible C (gauge g' A') (gauge g' A') L ∧
    restored C L g' A' = conjugated l (restored C L (lifted g (crossingNumber p n)) A) := by
  rw [shifted_number p h]
  exact deck_repair c L g A _ _ (fun B t => (pos B t).aligned_at n) ok

variable {J Aux G : Type} [Fintype J] [DecidableEq J] [Fintype Aux] [DecidableEq Aux]
    [Fintype G] [Fintype V]

theorem aux_lift (len : J → ℕ) (k : Colours len → (Aux → G) → V → Shift)
    (R : Colours len → (Aux → G) → (V → SU2) → (V → ℝ) → ℂ) :
    repairAuxRead len (fun q m g t => R q m (lifted g (k q m)) t) = repairAuxRead len R := by
  unfold repairAuxRead
  refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_
  have p : MeasurePreserving (frameMap (k q m)) (frames V) (frames V) := frame_law _
  exact congrArg (fun a => a * (colourWeight len q:ℂ) * (markWeight m:ℂ))
    (p.integral_comp' (fun g => ∫ t, R q m g t ∂Measure.pi (fun _ : V => priorities)))

variable {n m : ℕ} {A B T K S O : Type} [Fintype A] [Fintype B] [Fintype T] [Fintype K] {y : ℝ}

theorem complete_lift (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len : J → ℕ) (k : O → Colours len → (Aux → G) → V → Shift)
    (R : O → Colours len → (Aux → G) → (V → SU2) → (V → ℝ) → ℂ) (x : S) :
    completeRepairRead D len (fun o q m g t => R o q m (lifted g (k o q m)) t) x =
    completeRepairRead D len R x := by
  unfold completeRepairRead
  exact congrArg (fun f => D.read f x) (funext fun o => aux_lift len (k o) (R o))

theorem actual_read (D : CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=T) (K:=K) S O y)
    (len : J → ℕ) (k : O → Colours len → (Aux → G) → V → Shift) (C : ℕ)
    (L : O → Colours len → (Aux → G) → (V → ℝ) → List (Piece V))
    (W : O → V → V → SU2)
    (R : O → Colours len → (Aux → G) → (V → SU2) → (V → ℝ) → (V → V → SU2) → ℂ)
    (x : S) :
    completeRepairRead D len (fun o q m g t =>
      let f := lifted g (k o q m)
      R o q m f t (restored C (L o q m t) f (W o))) x =
    completeRepairRead D len (fun o q m g t =>
      R o q m g t (restored C (L o q m t) g (W o))) x :=
  complete_lift D len k (fun o q m g t => R o q m g t (restored C (L o q m t) g (W o))) x

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.frame_cov
#print axioms XuGap.MagneticGrid.FixedNet.rectangular_deck
#print axioms XuGap.MagneticGrid.FixedNet.aux_lift
#print axioms XuGap.MagneticGrid.FixedNet.complete_lift
#print axioms XuGap.MagneticGrid.FixedNet.actual_read

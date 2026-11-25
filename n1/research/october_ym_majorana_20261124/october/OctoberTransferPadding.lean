-- SPDX-License-Identifier: Apache-2.0
import YM.Extraction.Limits

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace OctoberRecovery.Sharp.TransferPadding
open YM YM.RG YM.Labels YM.Source YM.Lattice YM.Extraction

def vacuousChoice {X : Type*} (x : X) : X :=
  (show ∃ _ : X, True from ⟨x,trivial⟩).choose

section modification
variable {G : Gauge}

def dormantTransfer {d N p : ℕ} {F : Frame G d} {H : History G}
    (orig : TransferData F H N p) : TransferData F H N p :=
  { orig with entries := fun m v =>
      { orig.entries m v with x := (vacuousChoice orig |>.entries m v).x + F.e0 } }

theorem dormant_ne {d N p : ℕ} {F : Frame G d} {H : History G}
    (orig : TransferData F H N p) : dormantTransfer orig ≠ vacuousChoice orig := by
  intro h
  have coord := congrArg (fun T : TransferData F H N p => (T.entries 0 0).x 0) h
  have bad : (vacuousChoice orig |>.entries 0 0).x 0 + 1 = (vacuousChoice orig |>.entries 0 0).x 0 := by
    simpa only [dormantTransfer,Pi.add_apply,Frame.e0,Pi.single_eq_same] using coord
  apply one_ne_zero (α := ℂ)
  linear_combination bad


/-- Change entries only where the reference level lies above the cutoff.
    The terminal map is retained at every cutoff. -/
def atCutoff (C : Family G) (d N p : ℕ) :=
  if C.ref d ≤ N then C.factory d N p else dormantTransfer (C.factory d N p)

def family (C : Family G) : Family G := {C with factory := atCutoff C}

theorem makes (C : Family G) (original : C.Makes) : (family C).Makes where
  wilson := original.wilson
  sections := original.sections
  stages := original.stages
  places := original.places
  priced := original.priced
  calibrated d N p h := by
    change C.ref d ≤ N at h
    change (atCutoff C d N p).Based C.params (C.localSection d) (C.ref d)
    rw [atCutoff,if_pos h]
    exact original.calibrated d N p h

theorem early (C : Family G) (d N p : ℕ) (before : N < C.ref d) :
    (family C).factory d N p ≠ vacuousChoice ((family C).factory d N p) := by
  change atCutoff C d N p ≠ vacuousChoice (atCutoff C d N p)
  rw [atCutoff,if_neg (Nat.not_le.mpr before)]
  exact dormant_ne (C.factory d N p)

theorem cylinders (C : Family G) (d N p : ℕ) :
    @Family.O G (family C) N p d = @Family.O G C N p d := by
  funext v o
  change (atCutoff C d N p).cylinder (C.localSection d) v o =
    (C.factory d N p).cylinder (C.localSection d) v o
  by_cases fit : C.ref d ≤ N
  · rw [atCutoff,if_pos fit]
  rw [atCutoff,if_neg fit]
  rfl

theorem smears (C : Family G) (N p n : ℕ) (v : Fin n → C.book.Token)
    (t : Test n) : Order.smears (family C) N p v t = Order.smears C N p v t := by
  have numbers (x : Fin n → Site (C.side N p)) :
      (family C).numeric N p v x = C.numeric N p v x := by
    rw [Family.num,Family.num]
    apply MeasureTheory.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro U
    apply Finset.prod_congr rfl
    intro i _
    exact congrFun (congrFun (congrFun (cylinders C (v i).1 N p) (v i).2) (x i)) U
  unfold Order.smears
  apply congrArg (fun a : ℂ => (C.S.a N : ℂ)^(4*n)*a)
  exact Finset.sum_congr rfl (fun x _ => congrArg (fun z : ℂ => t (Order.cells C N p x)*z) (numbers x))

end modification
end OctoberRecovery.Sharp.TransferPadding

#print axioms OctoberRecovery.Sharp.TransferPadding.dormant_ne
#print axioms OctoberRecovery.Sharp.TransferPadding.makes
#print axioms OctoberRecovery.Sharp.TransferPadding.early
#print axioms OctoberRecovery.Sharp.TransferPadding.cylinders
#print axioms OctoberRecovery.Sharp.TransferPadding.smears

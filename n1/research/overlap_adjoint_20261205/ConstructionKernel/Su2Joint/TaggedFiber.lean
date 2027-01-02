import Su2Joint.Extraction

/-! All tags are carried on the entire Haar fiber. Projection to a chosen coefficient commutes with each step of repeated physical blocking. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type}

structure Tagged (n : ℕ) (J : Type) where
  value : Config n → Bra (Slot n ⊕ J)
  bounded : Observable n (Slot n ⊕ J) value

def Tagged.extract (D : Tagged n J) (L : List J) : Relative n :=
  ⟨_,D.bounded.linear (fun _ => coefficient (Slot n) L) (fun _ => .const _)⟩

variable [Fintype J]

def Tagged.step (D : Tagged (n*3) J) : Tagged n J :=
  ⟨_,integrate_observable (tagged_observable D.bounded)⟩

theorem Tagged.coefficients (D : Tagged (n*3) J) (L : List J) :
    D.step.extract L = push (D.extract L) := by
  have he : (D.step.extract L).value = (push (D.extract L)).value := by
    funext V
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    rw [map_sub,sub_eq_zero]
    change (φ.comp (coefficient (Slot n) L)) (integrate (tagged_observable D.bounded) V) =
      φ (integrate (conditional_observable (D.extract L).bounded) V)
    rw [integrate_apply,integrate_apply]
    apply integral_congr_ae
    exact Eventually.of_forall (fun w => congrArg φ
      (tagged_coefficient (rebuild V w) L (D.value (rebuild V w))))
  exact relative_ext he
where
  relative_ext {P Q : Relative n} (h : P.value = Q.value) : P = Q := by
    cases P
    cases Q
    simpa only [Relative.mk.injEq] using h

def Tagged.cost (ρ : Weights J) (D : Tagged n J) :=
  uniform (rowSize (Slot n) ρ (h:=2) (by norm_num)) D.value

variable (r : FixedRegulator)

def recorded : (j : ℕ) → Tagged (Block.period r j) J → Tagged r.geometry.n J
  | 0, D => D
  | j+1, D => recorded j (Tagged.step (n:=Block.period r j) D)

theorem recorded_cost (ρ : Weights J) (j : ℕ) (D : Tagged (Block.period r j) J) :
    (recorded r j D).cost ρ ≤ D.cost ρ := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact (ih _).trans (tagged_cost ρ (refined r j).geometry.even D.bounded)

theorem recorded_extract (j : ℕ) (D : Tagged (Block.period r j) J) (L : List J) :
    (recorded r j D).extract L = tower r j (D.extract L) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [recorded,ih,Tagged.coefficients,tower]

theorem recorded_physical (j : ℕ) (D : Tagged (Block.period r j) J) (L : List J) :
    ((recorded r j D).extract L).physical = iterateBlock r j (D.extract L).physical := by
  rw [recorded_extract,tower_physical]

end XuGap.Su2Construction.Joint
end

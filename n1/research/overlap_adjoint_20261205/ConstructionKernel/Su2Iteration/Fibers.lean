import Su2Iteration.History

/-! Every point of the final gauge space has a full fiber, represented without duplication, and every bounded Borel coefficient satisfies the Haar formula. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {r : FixedRegulator} {j : ℕ}

theorem History.entries (h : History r j) (U : Config (period r j)) :
    (h.assemble.symm U).2 = coarsen r j U := by
  have he := h.target (h.assemble.symm U).1 (h.assemble.symm U).2
  rw [Prod.mk.eta,h.assemble.apply_symm_apply] at he
  exact he.symm

def History.fiber (h : History r j) (V : r.gaugeConfig) :
    h.X ≃ {U : Config (period r j) // coarsen r j U = V} where
  toFun := fun w => ⟨h.assemble (w,V),h.target w V⟩
  invFun := fun U => (h.assemble.symm U.val).1
  left_inv w := by simp
  right_inv U := by
    rcases U with ⟨U,hu⟩
    apply Subtype.ext
    change h.assemble ((h.assemble.symm U).1,V) = U
    rw [← hu,← h.entries,Prod.mk.eta,h.assemble.apply_symm_apply]

theorem all_histories (r : FixedRegulator) (j : ℕ) : Function.Surjective (coarsen r j) := by
  induction j with
  | zero => exact Function.surjective_id
  | succ j ih => exact ih.comp (all_fibers (period r j))

theorem nested_bounded {F : Config (period r j) → ℂ} (h : Bounded (period r j) F) :
    Bounded r.geometry.n (nested r j F) := by
  induction j with
  | zero => exact h
  | succ j ih => exact ih (Bounded.fiber (n:=period r j) h)

theorem nested_integral {F : Config (period r j) → ℂ} (h : Bounded (period r j) F) :
    (∫ V, nested r j F V ∂linkMeasure r.geometry.n) = ∫ U, F U ∂linkMeasure (period r j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (Bounded.fiber (n:=period r j) h)).trans
      (haar_formula (n:=period r j) h.integrable).2

theorem nested_factor (r : FixedRegulator) (j : ℕ) {Z : Type} (G : Config (period r j) → Z → ℂ)
    (P : r.gaugeConfig → Z) (V : r.gaugeConfig) :
    nested r j (fun U => G U (P (coarsen r j U))) V =
    nested r j (fun U => G U (P V)) V := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nested,nested]
    unfold integrateFiber
    simp only [coarsen,rebuild_path]
    exact ih (fun U z => ∫ w, G (rebuild U w) z ∂fiberHaar (period r j))

end XuGap.Su2Construction.Block
end

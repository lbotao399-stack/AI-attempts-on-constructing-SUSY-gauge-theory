import ChargeLimit.FluxTransfer
import ChargeLimit.LowerTest

/-! The flux relations need only be tested on a generating lower
family. A separate algebraic action can be chosen at each inspection. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
open Complex
open Spectral Physical
namespace Flux

def Patches (G : Entries D) (S : ℝ → Three → D → D) : Prop :=
  ∀ t, 0 < t → ∀ x, ∃ q : Action D,
    q.Built x ∧ q.Mates G S t ∧ Coordinates G S t x (q.components G S t x)

theorem Patches.test (h : Patches G S) (hg : Gram G) (w : ShiftLaw G S) : Test G S := by
  intro t ht x
  obtain ⟨q,b,m,a⟩ := h t ht x
  exact ⟨_,a.axes w hg ht,1,_,q.exact_reading w hg ht b m a⟩

theorem Patches.words (h : Patches G S) (hg : Gram G) (w : ShiftLaw G S) :
    EuclideanWords G S := (h.test hg w).words hg w

end Flux

namespace Generation
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}
    (h : Generation G₀ G j) (k : Compatible G S₀ S j)
include h k

lemma shifts (hg : Gram G) (w : ShiftLaw G S) : ShiftLaw G₀ S₀ := by
  let C := hg.carrier
  have hu (s : ℝ) (hs : 0 < s) (a : Three) (x y : D₀) :
      G₀ x (S₀ s a y) = ⟪h.lower C x,w.step C s a (h.lower C y)⟫_ℂ := by
    rw [h.on_lower k C w hs]
    exact ((h.carrier C).form _ _).symm
  have hn (x : D₀) : ‖h.lower C x‖ = wordNorm G₀ x := (h.carrier C).length _
  constructor
  · intro t ht a x y
    rw [hu t ht,← (h.carrier C).form]
    change _ = ⟪h.lower C (S₀ t (-a) x),h.lower C y⟫_ℂ
    rw [← h.on_lower k C w ht,← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint,(w.equations C).reflect t ht]
  · intro s t hs ht a b x y
    rw [hu _ (add_pos hs ht),hu s hs,← h.on_lower k C w ht,
      (w.equations C).join s t hs ht]
    rfl
  · apply slow_of_bounded
    refine fun x => ⟨wordNorm G₀ x,fun t ht => ?_⟩
    rw [← hn,← hn,← h.on_lower k C w ht]
    exact contract_vec ((w.equations C).bound _ ht _) _
  intro x
  rw [← h.compare]
  refine (w.origin (j x)).congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [hu t ht,← C.form]
  change _ = (⟪C.eval (j x),w.step C t 0 (C.eval (j x))⟫_ℂ).re
  rw [w.action C ht]

theorem pauli_iff (hg : Gram G) (w : ShiftLaw G S) :
    PauliTest G S ↔ PauliTest G₀ S₀ := by
  rw [← w.pauli_iff hg,h.test_iff k hg.carrier w,
    (h.shifts k hg w).pauli_iff (h.carrier hg.carrier).gram]

theorem flux (hg : Gram G) (w : ShiftLaw G S) (a : Flux.Test G₀ S₀) :
    EuclideanWords G S :=
  (h.words_iff k hg w).mpr (a.words (h.carrier hg.carrier).gram (h.shifts k hg w))

theorem patches (hg : Gram G) (w : ShiftLaw G S) (a : Flux.Patches G₀ S₀) :
    EuclideanWords G S :=
  (h.words_iff k hg w).mpr (a.words (h.carrier hg.carrier).gram (h.shifts k hg w))

end Generation
end ChargeLimit.Heat

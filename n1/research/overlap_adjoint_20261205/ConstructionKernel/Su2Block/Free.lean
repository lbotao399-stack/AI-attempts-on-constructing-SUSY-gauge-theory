import Su2Block.Seam

/-! Disjoint solved links. The reference fiber consists of all other fine links, with no gauge restriction on either factor. -/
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

def solved (e : Link n) := piece e 2

theorem solved_injective (n : ℕ) : Function.Injective (solved (n:=n)) :=
  fun _ _ h => (piece_injective.mp h).1

abbrev Free (n : ℕ) := {l : Link (n*3) // l ∉ Set.range (solved (n:=n))}
abbrev Fiber (n : ℕ) := Free n → SU2

instance free_finite (n : ℕ) : Fintype (Free n) := by
  classical
  unfold Free
  infer_instance

def linkOrder (n : ℕ) : Free n ⊕ Link n ≃ Link (n*3) := by
  classical
  exact (Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.ofInjective solved (solved_injective n))
      (Equiv.refl (Free n))).trans (Equiv.Set.sumCompl _))

theorem free_order (i : Free n) : linkOrder n (.inl i) = i.val := rfl
theorem solved_order (e : Link n) : linkOrder n (.inr e) = solved e := rfl

def first (e : Link n) : Free n := ⟨piece e 0,by
  rintro ⟨j,h⟩
  exact (by decide : (2:Fin 3) ≠ 0) (piece_injective.mp h).2⟩

def second (e : Link n) : Free n := ⟨piece e 1,by
  rintro ⟨j,h⟩
  exact (by decide : (2:Fin 3) ≠ 1) (piece_injective.mp h).2⟩

theorem free_count (n : ℕ) :
    Fintype.card (Free n) = 320 * Fintype.card (Site n) := by
  have h := Fintype.card_congr (linkOrder n)
  rw [Fintype.card_sum] at h
  simp only [Link,Site,Fintype.card_prod,Fintype.card_fin] at h ⊢
  linear_combination h

def fiberHaar (n : ℕ) : Measure (Fiber n) := Measure.pi (fun _ : Free n => gaugeHaar)

instance fiber_probability (n : ℕ) : IsProbabilityMeasure (fiberHaar n) := by
  unfold fiberHaar
  infer_instance

end XuGap.Su2Construction.Block
end

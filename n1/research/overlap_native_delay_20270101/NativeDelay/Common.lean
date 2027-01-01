import NativeDelay.Period

/-! Necessary and sufficient input when the large-period onset must be chosen before the label list. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}

theorem kept_of_switch (h : ∀ d, (b d).first = r)
    (a : fam D = WeightTurn.combine (switched (restrict E b) J B)) :
    Kept r D E J := by
  intro d i p
  filter_upwards [eventually_ge_atTop ((b d).cutoff i)] with N q
  exact fun e v k => realized a d v k i N ⟨e,by rw [h];exact p,q⟩

theorem Kept.from_prices (a : Kept r D E J) : From r tr E J :=
  fun d i p => price_of_equal (a d i p)

theorem From.supply (h : From r tr E J) :
    ∃ b, (∀ d, (b d).first = r) ∧ ∀ B, Lift B → ∃! D : Renormalization tr,
      fam D = WeightTurn.combine (switched (restrict E b) J B) ∧ Kept r D E J := by
  obtain ⟨c,t,a⟩ := h.delay
  refine ⟨c,t,fun B u => ?_⟩
  obtain ⟨R,e,k⟩ := WeightTurn.build a u
  exact ⟨R,⟨e,kept_of_switch t e⟩,fun _ y => k _ y.1⟩

theorem common_iff :
    (∃ D : Renormalization tr, Kept r D E J) ↔ From r tr E J := by
  refine ⟨fun ⟨_,a⟩ => a.from_prices,fun h => ?_⟩
  obtain ⟨_,_,g⟩ := h.supply
  obtain ⟨B,k⟩ := exists_lift
  obtain ⟨D,⟨_,p⟩,_⟩ := g B k
  exact ⟨D,p⟩

theorem Kept.entry (a : Kept r D E J) (b : Kept r D' E J)
    (e : After r E) (p : r ≤ i) (v : Label) :
    ∀ᶠ N in atTop, D.ren i N v = D'.ren i N v := by
  obtain ⟨d,t⟩ := exists_dim v
  have k (m : Fin (d+1)) : ∀ᶠ N in atTop,
      D.ren i N (part m v) = D'.ren i N (part m v) := by
    filter_upwards [a m i p,b m i p,e m i p] with N f g u
    exact (f u _ (homogeneous_part m v)).trans (g u _ (homogeneous_part m v)).symm
  filter_upwards [eventually_all.mpr k] with N f
  rw [← parts t,map_sum,map_sum]
  exact Finset.sum_congr rfl fun m z => f ⟨m,Finset.mem_range.mp z⟩

end NativeDelay

#print axioms NativeDelay.kept_of_switch
#print axioms NativeDelay.Kept.from_prices
#print axioms NativeDelay.From.supply
#print axioms NativeDelay.common_iff
#print axioms NativeDelay.Kept.entry

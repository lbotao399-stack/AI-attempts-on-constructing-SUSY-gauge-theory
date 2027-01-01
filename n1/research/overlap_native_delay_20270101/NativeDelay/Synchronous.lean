import NativeDelay.Common
import NativeDelay.Tests

/-! All costs and all cutoff onsets may still depend on both the weight and the period. -/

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

open WeightTurn Recon.Quarter
variable {tr : Trajectory} {P : Panels tr} {D : Renormalization tr}
  {d i N : ℕ} {v : Label}
variable {r : ℕ}

def Audited (r : ℕ) (P : Panels tr) :=
  ∀ d i, r ≤ i → ∃ m, InputsAt (single (P d i) i m) d

theorem Audited.prices (a : Audited r P) : From r tr (cells P) (actual P) := by
  intro d i p
  obtain ⟨_,h⟩ := a d i p
  exact panel h

theorem After.live (t : After r (tested P)) : After r (cells P) := by
  intro d i g
  filter_upwards [t d i g] with N h
  exact h.choose

theorem Audited.select (a : Audited r P) (t : After r (tested P)) :
    ∃ b : ℕ → Delay, (∀ d, (b d).first = r) ∧
      Priced tr (restrict (cells P) b) (actual P) ∧
      ∀ d i N, restrict (cells P) b d i N → tested P d i N := by
  obtain ⟨c,p,h⟩ := a.prices.delay
  have g (d i : ℕ) : ∃ m, ∀ N ≥ m, r ≤ i → tested P d i N := by
    by_cases k : r ≤ i
    · obtain ⟨m,f⟩ := eventually_atTop.mp (t d i k)
      exact ⟨m,fun N u _ => f N u⟩
    exact ⟨0,fun _ _ e => (k e).elim⟩
  choose m w using g
  refine ⟨fun d => ⟨r,fun i => max ((c d).cutoff i) (m d i)⟩,fun _ => rfl,
    inherit_price h ?_,?_⟩
  · intro d i N b
    exact ⟨b.1,by rw [p];exact b.2.1,le_of_max_le_left b.2.2⟩
  · intro d i N b
    exact w d i N (le_of_max_le_right b.2.2) b.2.1

theorem Audited.aligned (a : Audited r P) (t : After r (tested P)) :
    ∃ b : ℕ → Delay, (∀ d, (b d).first = r) ∧ ∀ B, Lift B →
      ∃! D : Renormalization tr,
      fam D = WeightTurn.combine (switched (restrict (cells P) b) (actual P) B) ∧
      Kept r D (cells P) (actual P) ∧ Aligned D := by
  obtain ⟨c,k,h,e⟩ := a.select t
  refine ⟨c,k,fun B j => ?_⟩
  obtain ⟨R,v,g⟩ := WeightTurn.build h j
  have u := (glued_turn j v).mpr fun _ _ p i N q => at_cell p (e _ i N q)
  exact ⟨R,⟨v,kept_of_switch k v,u⟩,fun _ y => g _ y.1⟩

end NativeDelay

#print axioms NativeDelay.Audited.prices
#print axioms NativeDelay.After.live
#print axioms NativeDelay.Audited.select
#print axioms NativeDelay.Audited.aligned

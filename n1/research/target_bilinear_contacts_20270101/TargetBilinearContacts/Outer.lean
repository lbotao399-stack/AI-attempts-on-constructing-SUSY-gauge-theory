import TargetBilinearContacts.TwoWords

/-! Finite sums of separated readings can use cutoff-dependent recovering rows after the estimate. No bound on the number of patches is implicit. -/

namespace TargetBilinearContacts
open YM.CF Paper Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
open YM.Lattice YM.CF.Lat
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}
open TargetCenteredSusceptibility hiding price
open TargetMassCoefficients MeasureTheory
open DoubledMassTarget DoubledMassNativePhase DoubledMassNativeJets
open DoubledMassNativeIntegrability
open scoped Real
variable {c : SU2 → ℝ}
open Matrix
open TargetOverlapRow
open TargetForceContacts

open DoubledMassNativeReparam TargetWardResponse
open DoubledMassJet
open scoped ComplexOrder
variable {Z : Matrix Paper.Field Paper.Field ℂ}
open TargetReconstruction
variable {p : ℕ → ℝ} {n : ℕ → ℕ → ℕ+} {b : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
  {F : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
variable {h : ℝ}
theorem finite_readings {ι : Type*} (S : Finset ι) (f : ℕ → ι → ℂ)
    (b : ∀ i ∈ S, ∃ t : ℝ, ∀ᶠ j in atTop, ‖f j i‖ ≤ t) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖∑ i ∈ S, f j i‖ ≤ C := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Eventually.of_forall fun _ => by simp⟩
  | @insert a S ha ih =>
    obtain ⟨t,h⟩ := b a (Finset.mem_insert_self _ _)
    obtain ⟨u,k⟩ := ih (fun i hi => b i (Finset.mem_insert_of_mem hi))
    refine ⟨t+u,?_⟩
    filter_upwards [h,k] with j hj kj
    rw [Finset.sum_insert ha]
    exact (norm_add_le _ _).trans (add_le_add hj kj)

theorem outer_one (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hz : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) (u v : Bool) :
    ∃ C : ℝ, ∀ᶠ j in atTop,
      ‖zeroMode (n m j) (p m / n m j) (b m j) c (F m j) u v -
        probe (n m j) (p m / n m j) (b m j) c (F m j) (mask hp hh) u v‖ ≤ C := by
  have a := finite_readings (farPairs hp hh)
    (fun j z => X.value c b m j (pairWord X hp hh z u v))
    (fun _ hz' => hb m _ (pair_apart X hp hh hz' u v))
  obtain ⟨C,t⟩ := a
  refine ⟨C,?_⟩
  filter_upwards [t] with j hj
  rw [← probe_split _ _ _ _ _ hp hh u v,add_sub_cancel_left]
  simpa only [pair_value X hc hp hh j (hz j)] using hj

theorem outer (X : RawArray p n F) (hc : IsCutoff c) {m : ℕ} (hp : 0 < p m)
    (hh : 0 < h) (hz : ∀ j, Blocks (F m j)) (hb : X.Bounded c b) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ∀ u v,
      ‖zeroMode (n m j) (p m / n m j) (b m j) c (F m j) u v -
        probe (n m j) (p m / n m j) (b m j) c (F m j) (mask hp hh) u v‖ ≤ C := by
  choose D t using outer_one X hc hp hh hz hb
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (Function.uncurry D)
  refine ⟨C,eventually_all.mpr fun u => eventually_all.mpr fun v => ?_⟩
  filter_upwards [t u v] with j hj
  exact hj.trans (hC (Set.mem_range_self (f := Function.uncurry D) (u,v)))

end
end TargetBilinearContacts

#print axioms TargetBilinearContacts.finite_readings
#print axioms TargetBilinearContacts.outer_one
#print axioms TargetBilinearContacts.outer

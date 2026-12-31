import VacuumShare.Rows

/-! The initial period can be chosen after both the price and the edge hypotheses start. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

theorem grace {A : ℝ} (ok : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Priced S d A i N)
    (m : ∀ᶠ i in atTop, ∀ᶠ N in atTop, Edge F d K C i N) :
    ∃ a b, (∀ N, usable S d K C a b A 0 N) ∧
      ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N := by
  obtain ⟨a,h⟩ := eventually_atTop.mp (m.and ok)
  obtain ⟨b,u⟩ := eventually_atTop.mp ((h (a+0) (Nat.le_add_right _ _)).2)
  have t : Tendsto (fun N => b+N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N b) tendsto_id
  have base : ∀ N, usable S d K C a b A 0 N :=
    fun N => ⟨u _ (Nat.le_add_right _ _), fun j e => by omega⟩
  refine ⟨a,b,base,?_⟩
  rintro (_|i)
  · exact Eventually.of_forall base
  · filter_upwards [t.eventually ((h (a+(i+1)) (Nat.le_add_right _ _)).2), t.eventually ((h (a+i) (Nat.le_add_right _ _)).1)]
      with N price step
    exact ⟨price, fun j e => by rw [Nat.succ.inj e] at step; exact step⟩

end VacuumShare

#print axioms VacuumShare.grace

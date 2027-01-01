import PressureDrift.Stretch
import PressureDrift.Pair

/-! Move a small upper reading back by half the displacement. Only the *next* period needs the estimate in the rightward direction. -/

noncomputable section

open Filter Topology Set Function
open scoped ENNReal
open MeasureTheory VacuumShare
namespace PressureDrift

open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open PressureRatio PressureWindow Recon Recon.OnePt SignedPressure
variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C η : ℝ} {u : ℕ → ℝ}

variable {D k M W α τ ε b : ℝ} {G H g h : ℝ → ℝ}

def Spot (F : CouplingFamily) (W ε b : ℝ) (G g : ℝ → ℝ) : Prop :=
  ∃ x ∈ F.I, x ≤ b ∧ G x ≤ W ∧ g x ≤ ε

theorem one_return (width : F.lo+4*C ≤ F.hi) (p : 0 < τ) (q' : τ < α) (s : α ≤ C)
    (t : k ≤ 1) (d : 0 < D) (pay : 2*M/(α-τ) ≤ W)
    (lo : F.lo+C ≤ b) (hi : b ≤ F.lo+3*C)
    (a : Budget F.lo F.hi k M G) (u : Budget F.lo F.hi k M H)
    (e : Transport F C α k D g h) (c : Falls F H h W (ε/2/D))
    (o : Spot F W (ε/2/D) b H h) :
    Spot F W ε (b-τ) G g := by
  obtain ⟨x,hx,l,q,f⟩ := o
  obtain ⟨ξ,j,r⟩ := e
  let z := max (F.lo+C) x
  have zz : z ≤ b := max_le lo l
  have xl : F.lo+C ≤ z := le_max_left ..
  have w : z+(α-τ) ≤ F.lo+3*C+α := by linarith
  have v : z+(α-τ) ≤ F.hi := by linarith
  have hq : z < z+(α-τ) := by linarith
  have b' := sub_stretch (F := F) j xl w
  obtain ⟨y,hy,l₁,l₂⟩ := affordable (F := F) t hq (by linarith) v a u b'
  rw [add_sub_cancel_left] at l₁ l₂
  have mem := Icc_subset_Icc xl w hy
  have by' : y ∈ F.I := ⟨by linarith [hy.1],hy.2.trans v⟩
  have up := c x hx y by' ((le_max_right _ _).trans hy.1) q (l₂.trans pay)
  obtain ⟨m,rel⟩ := r y mem
  refine ⟨ξ y,j.into mem,by linarith [hy.2],l₁.trans pay,?_⟩
  rw [rel,mul_comm]
  apply (le_div_iff₀ d).mp
  exact up.trans ((add_le_add f le_rfl).trans_eq (by rw [← add_div,add_halves]))

end PressureDrift

#print axioms PressureDrift.one_return

import VacuumShare.Auxiliary
import VacuumShare.Finite

/-! Only the negative part after weighting by the A share enters the argument. The usual sign on all couplings suffices. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace VacuumShare

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

def WeightedSign (S : Disk F) (d : ℕ) (C : ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > 0, ∀ᶠ i in atTop, ∀ x ∈ Ioo F.lo (F.lo+4*C), ∀ c, StrictMono c →
    ∀ H r e, LimitsAt S x (i*d) c H r e → H ≤ B → -e ≤ ε*(1+r)

theorem weighted (hd : 0 < d) (width : F.lo+4*C ≤ F.hi)
    (z : EnergyNonneg S) : WeightedSign S d C := by
  intro B ε hε
  filter_upwards [(strict_period hd).tendsto_atTop.eventually (z B ε hε)] with i hi
  intro x hx c hc H r e a u
  exact (hi x ⟨hx.1, hx.2.trans_le width⟩ c hc H r e a u).trans
    (le_mul_of_one_le_right hε.le (le_add_of_nonneg_right a.pos.le))

theorem raw_sign {a b : ℕ} {A : ℝ}
    (good : ∀ i, ∀ᶠ N in atTop, usable S d K C a b A i N)
    (width : F.lo+4*C = F.hi) (sign : WeightedSign S d C) :
    Scaled (completed S d K C a b A) := by
  have t : Tendsto (fun i => a+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i a) tendsto_id
  intro B ε hε
  filter_upwards [t.eventually (sign B ε hε)] with i hi
  intro x hx c hc H r e z
  change x ∈ Ioo F.lo F.hi at hx
  exact hi x (by rwa [width]) _ (fun _ _ k => Nat.add_lt_add_left (hc k) b) H r e (late_at good hc hx z)

end VacuumShare

#print axioms VacuumShare.weighted
#print axioms VacuumShare.raw_sign

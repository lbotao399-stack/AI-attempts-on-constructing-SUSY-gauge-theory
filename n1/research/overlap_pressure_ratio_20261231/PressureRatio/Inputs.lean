import PressureRatio.Choice
import PressureRatio.Equivalence
import VacuumShare.Inputs

/-! The comparison and the sign estimate must use one witness. It is existential inside the proposition and never becomes extra data of the chosen trajectory. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift
open Recon Recon.OnePt

namespace PressureRatio

variable {F : CouplingFamily} {S : Disk F} {j l d K : ℕ} {C : ℝ}

structure FiveAt {fam : CouplingFamily} (S : Disk fam) (l K : ℕ) (C : ℝ) (u : ℕ → ℝ) : Prop where
  size : PartitionSize S
  comparison : Comparison S (l*K) C u
  floor : LateFloor S (l*K)
  shift : Narrow fam l K C
  sign : AtScaleSign S (l*K) C u

def PressureFive (S : Disk F) (l K : ℕ) (C : ℝ) : Prop :=
  ∃ u, FiveAt S l K C u

theorem of_share (h : ShareFive S l K C) : PressureFive S l K C := by
  refine ⟨fun _ => 1,h.size,⟨⟨fun _ => one_pos,fun _ => le_rfl,?_⟩,?_⟩,h.floor,h.shift,?_⟩
  · simp
  · simpa only [part,one_mul,fraction,Visible] using h.visible
  · simpa only [WeightedSign,AtScaleSign,one_mul] using h.sign

theorem sign_of_original (hd : 0 < d) (width : F.lo+4*C ≤ F.hi)
    (h : EnergyNonneg S) {u : ℕ → ℝ} (p : ∀ i, 0 < u i) :
    AtScaleSign S d C u := by
  intro B ε hε
  filter_upwards [(strict_period hd).tendsto_atTop.eventually (h B ε hε)] with i hi
  intro x hx c hc H r e a k
  exact (hi x ⟨hx.1,hx.2.trans_le width⟩ c hc H r e a k).trans
    (le_mul_of_one_le_right hε.le (le_add_of_nonneg_right (mul_pos (p i) a.pos).le))

theorem of_area (lat : Lattices F j l) (hK : 0 < K) (hc : 0 < C)
    (width : F.lo+4*C ≤ F.hi) (size : PartitionSize S) (floor : LateFloor S (l*K))
    (shift : Narrow F l K C) (sign : EnergyNonneg S) (h : Sublevel S (l*K) C) :
    PressureFive S l K C := by
  obtain ⟨u,hu⟩ := of_sublevel lat size hc width h
  exact ⟨u,size,hu,floor,shift,sign_of_original (Nat.mul_pos lat.pos hK) width sign hu.1.pos⟩

theorem necessary (lat : Lattices F j l) (hK : 0 < K) (hc : 0 < C)
    (width : F.lo+4*C ≤ F.hi) (h : PressureFive S l K C) :
    Sublevel S (l*K) C := by
  obtain ⟨_,p⟩ := h
  exact sublevel_of_comparison lat (Nat.mul_pos lat.pos hK) p.size hc width p.comparison

end PressureRatio

#print axioms PressureRatio.of_share
#print axioms PressureRatio.sign_of_original
#print axioms PressureRatio.of_area
#print axioms PressureRatio.necessary

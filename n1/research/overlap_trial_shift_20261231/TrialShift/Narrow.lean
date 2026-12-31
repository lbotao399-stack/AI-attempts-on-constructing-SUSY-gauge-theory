import TrialShift.Select

/-! Match only the left strip, only on late retained pairs and with a separate cutoff threshold for each pair. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

universe u v

def Narrow (F : CouplingFamily) (l K : ℕ) (C : ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ x ∈ Icc (F.lo+C) (F.lo+4*C),
    ∃ y ∈ Icc (x-C) x, (F.tr x).β ((i+1)*(l*K)) N = (F.tr y).β (i*(l*K)) (N+K)

theorem of_full (h : CouplingShift F l K C) (width : F.lo + 4*C ≤ F.hi) : Narrow F l K C := by
  refine Eventually.of_forall fun i => Eventually.of_forall fun N x hx => ?_
  rw [Nat.succ_mul]
  exact h _ _ _ ⟨hx.1, hx.2.trans width⟩

theorem of_pair {κ : ℝ} (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ReadPair.{u,v} (strip F hc width) κ C (l*K) K i N) :
    Narrow F l K C := late_of_samples (F := strip F hc width) hc h

theorem choose (lat : Lattices F j l) (hK : 0 < K)
    (S : Disk F) (hc : 0 < C) (width : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S) (tw : TwistBound S) (pt : PointFloor S (l*K))
    (links : Narrow F l K C) (sign : EnergyNonneg S)
    {Q : ℕ → ℝ → Prop}
    (cond : ∀ n, ∀ᵐ x ∂volume.restrict (Energy.cut F hc (Recon.room hc width)).I, Q n x) :
    ∃ x ∈ (Energy.cut F hc (Recon.room hc width)).I, (∀ n, Q n x) ∧
      ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hu : StrictMono c),
        Energy.Choice ((F.tr x).sub p c hp hu) ∧
        BoundsSplit.VacuumLower (tr := (F.tr x).sub p c hp hu)
          (fun i N => S.w x (p i) (c N)) := by
  have sl : Lattices (strip F hc width) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  have sp : (strip F hc width).lo + 4*C ≤ (strip F hc width).hi := le_rfl
  have sub : (Energy.cut (strip F hc width) hc (Recon.room hc sp)).I ⊆
      (Energy.cut F hc (Recon.room hc width)).I := Icc_subset_Icc le_rfl width
  obtain ⟨x,hx,a⟩ := late_choice sl hK (restrictDisk hc width S) hc sp size
    (fun i x hx => tw i x (subset_strip hc width hx)) (point_strip hc width size pt)
    links (sign_strip hc width sign) (Q := Q)
    (fun n => ae_restrict_of_ae_restrict_of_subset sub (cond n))
  exact ⟨x,sub hx,a⟩

end TrialShift

#print axioms TrialShift.of_full
#print axioms TrialShift.of_pair
#print axioms TrialShift.choose

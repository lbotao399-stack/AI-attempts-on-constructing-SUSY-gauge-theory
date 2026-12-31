import SectorGap.ShiftLimits
import SectorGap.DiskFamily

/-!
# Interchangeable normalization of the ordinary vacuum

The bound is simultaneous over every anchored analytic subtraction
on this disk. Each individual estimate has its own intensive constant.
The cutoff and period choices do not depend on the subtraction.
-/

noncomputable section
open LatticeGap LatticeDag LatticeDag.Energy
namespace SectorGap.Subtraction
open EnergyGrid
variable {fam : CouplingFamily} {S T : Disk fam}

def EveryLower (fam : CouplingFamily) (R x : ℝ) (p c : ℕ → ℕ)
    (hp : StrictMono p) (hc : StrictMono c) : Prop :=
  ∀ T : Disk fam, T.R = R → Ordinary T →
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
      (fun i N => T.w x (p i) (c N))

theorem simultaneous (a : Ordinary S) {x : ℝ} (hx : x ∈ fam.I)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
        (fun i N => S.w x (p i) (c N)) ↔ EveryLower fam S.R x p c hp hc :=
  ⟨fun h T rad b => (a.close b rad.symm).on_selection hx hp hc h,fun t => t S rfl a⟩

theorem local_iff {l K : ℕ} {C : ℝ} (r : S.R = T.R)
    {U W : ℕ → ℕ → ℂ → ℂ} (u : Formulas S U) (w : Formulas T W)
    (b : PartitionBound S) (d : PartitionBound T)
    (a : OnePoint S) (z : OnePoint T)
    (s : CouplingRate S) (t : CouplingRate T)
    (hol : PartitionHolomorphic) (f : FluxNonneg) :
    Local S l K C ↔ Local T l K C := by
  have m := partitionSize u hol s b
  have n := partitionSize w hol t d
  have h := (ordinary u m a).close (ordinary w n z) r
  have eq := h.tests m n s t f
  exact ⟨fun q => ⟨d,z,h.small q.small,t,q.shift,eq.mp q.tests⟩,
    fun q => ⟨b,a,h.symm.small q.small,s,q.shift,eq.mpr q.tests⟩⟩

open FromMoments in
theorem inputs_iff {l K : ℕ} {C : ℝ} (u w : PhysicalSector.Bare fam) (r : u.R = w.R)
    (b : Bound u) (d : Bound w) (a : Anchor u) (z : Anchor w)
    (s : Rate u) (t : Rate w) (hol : PartitionHolomorphic) (f : FluxNonneg) :
    FromMoments.Inputs u l K C ↔ FromMoments.Inputs w l K C := by
  rw [grid_iff u hol,grid_iff w hol]
  exact local_iff r u.formulas w.formulas ((bound_iff u).mp b) ((bound_iff w).mp d)
    ((anchor_iff u).mp a) ((anchor_iff w).mp z) s t hol f

end SectorGap.Subtraction

#print axioms SectorGap.Subtraction.simultaneous
#print axioms SectorGap.Subtraction.local_iff
#print axioms SectorGap.Subtraction.inputs_iff

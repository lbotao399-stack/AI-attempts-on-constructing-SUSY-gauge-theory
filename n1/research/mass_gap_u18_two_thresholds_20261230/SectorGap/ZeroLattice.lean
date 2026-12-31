import SectorGap.ScalarCost
import SectorGap.DiskFamily
import Recon.Proof.Partition
import PhysicalSector.Positive

/-!
# The zero list exists on every box of the original family

The only analytic data are the bare coupling on a doubled disk and
its agreement with the actual trajectory. No subtraction is prescribed.
The count of zeros may grow without bound at this stage.
-/

noncomputable section
open Metric Set LatticeGap LatticeDag.Energy
open scoped ComplexConjugate
namespace SectorGap.ZeroGrid

structure Drive (fam : CouplingFamily) where
  R : ℝ
  pos : 0 < R
  lo : 0 ≤ fam.lo
  hi : fam.hi ≤ R/8
  b : ℕ → ℕ → ℂ → ℂ
  hol : ∀ i N, DifferentiableOn ℂ (b i N) (ball 0 (2*R))
  cont : ∀ i N, ContinuousOn (b i N) (closedBall 0 (2*R))
  actual : ∀ i N, ∀ x ∈ fam.I, b i N x = ((fam.tr x).β i N : ℂ)

variable {fam : CouplingFamily} (d : Drive fam)

def Drive.A (i N : ℕ) (z : ℂ) :=
  zA ((fam.tr fam.lo).size i N) (d.b i N z)

def Drive.P (i N : ℕ) (z : ℂ) :=
  zP ((fam.tr fam.lo).size i N) (d.b i N z)

theorem Drive.sub : ball (0:ℂ) d.R ⊆ ball 0 (2*d.R) :=
  ball_subset_ball (by linarith [d.pos])

theorem Drive.ordinary (i N : ℕ) :
    DifferentiableOn ℂ (d.A i N) (ball 0 (2*d.R)) :=
  (Recon.partitionHolomorphic _).1.comp_differentiableOn (d.hol i N)

theorem Drive.magnetic (i N : ℕ) :
    DifferentiableOn ℂ (d.P i N) (ball 0 (2*d.R)) :=
  (Recon.partitionHolomorphic _).2.comp_differentiableOn (d.hol i N)

theorem Drive.reflect (i N : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) d.R) :
    d.A i N (conj z) = conj (d.A i N z) := by
  refine SymmetricLog.symmetric d.lo fam.lt d.hi ((d.ordinary i N).mono d.sub)
    (fun x hx => ?_) hz
  rw [Drive.A,d.actual i N x hx,(PhysicalSector.actual_real fam x i N).1,Complex.ofReal_im]

theorem Drive.center (i N : ℕ) : d.A i N 0 ≠ 0 := by
  have s := SymmetricLog.symmetric d.lo fam.lt d.hi ((d.hol i N).mono d.sub)
    (fun x hx => by rw [d.actual i N x hx,Complex.ofReal_im]) (mem_ball_self d.pos)
  rw [map_zero] at s
  have e : d.b i N 0 = ((d.b i N 0).re : ℂ) := by
    have k := congrArg Complex.im s
    rw [Complex.conj_im] at k
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  rw [Drive.A,e]
  have p := (PhysicalSector.real_positive ((fam.tr fam.lo).lattice i N) (d.b i N 0).re).1
  intro h
  exact p.ne' (congrArg Complex.re h)

theorem Drive.chart (i N : ℕ) : Nonempty (Chart d.R (d.A i N)) :=
  exists_chart d.pos (d.ordinary i N)
    ((Recon.partitionHolomorphic _).1.continuous.comp_continuousOn (d.cont i N)) (d.center i N)

/-- The factor on the right must be analytic throughout the doubled disk
and free of zeros on the closed region containing all stated roots.
The factor is existential. The readings use only n and a. -/
structure Listing (d : Drive fam) where
  n : ℕ → ℕ → ℕ
  a : ∀ i N, Fin (n i N) → ℂ
  inner : ∀ i N j, ‖a i N j‖ ≤ 2/3
  full : ∀ i N, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 (2*d.R)) ∧
    (∀ z ∈ ball (0:ℂ) (2*d.R), d.A i N z = value (a i N) (coord d.R z) * H z) ∧
    ∀ z, ‖coord d.R z‖ ≤ 2/3 → H z ≠ 0

theorem Drive.exists_list : Nonempty (Listing d) := by
  let C (i N : ℕ) := Classical.choice (d.chart i N)
  exact ⟨⟨fun i N => (C i N).n,fun i N => (C i N).a,fun i N => (C i N).inner,
    fun i N => ⟨(C i N).H,(C i N).reg,(C i N).split,(C i N).nz⟩⟩⟩

namespace Listing
variable {d : Drive fam} (L : Listing d)

def assemble (i N : ℕ) : Chart d.R (d.A i N) :=
  let H := (L.full i N).choose
  let h := (L.full i N).choose_spec
  ⟨L.n i N,L.a i N,L.inner i N,H,h.1,h.2.1,h.2.2,
    Classical.choice (SymmetricLog.exists_price d.pos (h.1.mono d.sub)
      (fun z hz => h.2.2 z (coord_bound d.pos hz)))⟩

def scalar : PhysicalSector.Bare fam where
  R := d.R
  pos := d.pos
  lo := d.lo
  hi := d.hi
  b := d.b
  bare := d.actual
  W i N := (L.assemble i N).price.W
  hol i N := (L.assemble i N).price.hol
  real i N x _ := (L.assemble i N).price.real x

theorem roots (i N : ℕ) {z : ℂ} (hz : ‖coord d.R z‖ ≤ 2/3) :
    d.A i N z = 0 ↔ ∃ j, coord d.R z = L.a i N j :=
  (L.assemble i N).hits d.pos hz

theorem ordinary_bound (i N : ℕ) (z : ℂ) (hz : z ∈ ball (0:ℂ) d.R) :
    ‖L.scalar.disk.F i N z‖ ≤ 1 :=
  (L.assemble i N).bounded d.pos (d.reflect i N) hz

end Listing
end SectorGap.ZeroGrid

#print axioms SectorGap.ZeroGrid.Drive.sub
#print axioms SectorGap.ZeroGrid.Drive.ordinary
#print axioms SectorGap.ZeroGrid.Drive.magnetic
#print axioms SectorGap.ZeroGrid.Drive.reflect
#print axioms SectorGap.ZeroGrid.Drive.center
#print axioms SectorGap.ZeroGrid.Drive.chart
#print axioms SectorGap.ZeroGrid.Drive.exists_list
#print axioms SectorGap.ZeroGrid.Listing.roots
#print axioms SectorGap.ZeroGrid.Listing.ordinary_bound

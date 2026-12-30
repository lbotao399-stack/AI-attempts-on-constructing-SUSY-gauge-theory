import PhysicalSector.Physical
import PhysicalSector.Construction
import PhysicalSector.Interval

/-! All restrictions of the two lattice indices are kept. The scalar
from the disk is carried along them to the undivided integral. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeDag.NameList LatticeDag.BoundsSplit
namespace PhysicalSector

/-- One common choice of the ordinary fields, the scalar subtractions
and the auxiliary torus. The equalities of trajectories are only
required after setting the residual mass to zero. -/
def Sources (tr : Trajectory) (w : ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Programme) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    BoundsSplit.massless P.tr = BoundsSplit.massless (tr.sub p c hp hc) ∧
    ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ WordData P op D X n o ∧
      XuGap.Filled.CellSources D (fun i N => w (p i) (c N)) ∧ Estimates P op X n o

/-- This is the exact zero-mass trajectory at the original bare
couplings. Its further cutoff depends on the real coupling. -/
def Obtained (tr : Trajectory) (w : ℕ → ℕ → ℝ) (j l : ℕ) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    let t := (BoundsSplit.massless tr).sub p c hp hc
    ExplicitLattice t j l ∧ Energy.Choice t ∧
    VacuumLower (tr := t) (fun i N => w (p i) (c N)) ∧ OnTrajectory t

theorem obtain_trajectory {tr : Trajectory} {w : ℕ → ℕ → ℝ} {j l : ℕ}
    (lat : ExplicitLattice tr j l) (ch : Energy.Choice tr)
    (lower : VacuumLower (tr := tr) w) (h : Sources tr w) : Obtained tr w j l := by
  obtain ⟨P, p, c, hp, hc, e, op, D, X, n, o, ha, data, cells, estimates⟩ := h
  have g : ExplicitLattice P.tr j l := ExplicitLattice.of_massless e (lat.sub hp hc)
  have b := vacuum_same e (vacuum_sub lower hp hc)
  obtain ⟨t, E, s, d, G, S, ξ, r⟩ :=
    construct P op D X n o (choice_of_massless e (ch.sub hp hc)) (g.grid ha) data b cells estimates
  have mp := hp.comp s.hp
  have mc := hc.comp s.hc
  have z : ExplicitLattice (BoundsSplit.massless tr) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  have y : Energy.Choice (BoundsSplit.massless tr) := ⟨ch.ratio, ch.energy⟩
  have x : VacuumLower (tr := BoundsSplit.massless tr) w := lower
  exact ⟨p ∘ s.p, c ∘ s.c, mp, mc, z.sub mp mc, y.sub mp mc, vacuum_sub x mp mc,
    withLimit P t, E, auxOf X t, s, congrArg (fun tr : Trajectory => tr.sub s.p s.c s.hp s.hc) e,
    d, G, S, ξ, r⟩

theorem Obtained.sub {tr : Trajectory} {w : ℕ → ℕ → ℝ} {j l : ℕ}
    {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (h : Obtained (tr.sub p c hp hc) (fun i N => w (p i) (c N)) j l) : Obtained tr w j l := by
  obtain ⟨q, r, hq, hr, a⟩ := h
  exact ⟨p ∘ q, c ∘ r, hp.comp hq, hc.comp hr, a⟩

#print axioms PhysicalSector.Sources
#print axioms PhysicalSector.Obtained
#print axioms PhysicalSector.obtain_trajectory
#print axioms PhysicalSector.Obtained.sub
end PhysicalSector

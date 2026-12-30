import PhysicalSector.Registered
import PhysicalSector.Interval

/-! One actual subtrajectory of the specified input. The scalar, the
bare coupling and the lattice spacing are pulled along the same maps. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeDag.NameList LatticeDag.BoundsSplit LatticeDag.Construct
namespace PhysicalSector

variable {tr : Trajectory} {w : ℕ → ℕ → ℝ} {j l : ℕ}

/-- The remaining programme data on a thinning. -/
def ProgrammeData (tr : Trajectory) : Prop :=
  ∃ (P : Programme) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    BoundsSplit.massless P.tr = BoundsSplit.massless (tr.sub p c hp hc) ∧
    ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ OneMap.Renorm X D ∧
      ListConditions n ∧ Residual P op D X n o

def OnLattices (tr : Trajectory) (w : ℕ → ℕ → ℝ) (j l : ℕ) : Prop :=
  ∃ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    let t := (BoundsSplit.massless tr).sub p c hp hc
    ExplicitLattice t j l ∧ Energy.Choice t ∧
    VacuumLower (tr := t) (fun i N => w (p i) (c N)) ∧ Registered t

theorem on_lattices (lat : ExplicitLattice tr j l) (ch : Energy.Choice tr)
    (lower : VacuumLower (tr := tr) w) (h : ProgrammeData tr) : OnLattices tr w j l := by
  obtain ⟨P, p, c, hp, hc, e, op, D, X, n, o, ha, ren, li, data⟩ := h
  have g : ExplicitLattice P.tr j l := ExplicitLattice.of_massless e (lat.sub hp hc)
  obtain ⟨G, t, _, z⟩ := data.construct (choice_of_massless e (ch.sub hp hc)) (g.grid ha) ren li
  obtain ⟨s, pair⟩ := selection z (windows_of_twisted data.twistedPair)
  have r := register z s pair
  have mp := hp.comp s.hp
  have mc := hc.comp s.hc
  have x : ExplicitLattice (BoundsSplit.massless tr) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  have y : Energy.Choice (BoundsSplit.massless tr) := ⟨ch.ratio, ch.energy⟩
  have b : VacuumLower (tr := BoundsSplit.massless tr) w := lower
  refine ⟨p ∘ s.p, c ∘ s.c, mp, mc, x.sub mp mc, y.sub mp mc, vacuum_sub b mp mc, ?_⟩
  change Registered ((BoundsSplit.massless (tr.sub p c hp hc)).sub s.p s.c s.hp s.hc)
  rw [← e]
  exact r

theorem OnLattices.sub {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (h : OnLattices (tr.sub p c hp hc) (fun i N => w (p i) (c N)) j l) :
    OnLattices tr w j l := by
  obtain ⟨q, r, hq, hr, a⟩ := h
  exact ⟨p ∘ q, c ∘ r, hp.comp hq, hc.comp hr, a⟩

#print axioms PhysicalSector.ProgrammeData
#print axioms PhysicalSector.OnLattices
#print axioms PhysicalSector.on_lattices
#print axioms PhysicalSector.OnLattices.sub
end PhysicalSector

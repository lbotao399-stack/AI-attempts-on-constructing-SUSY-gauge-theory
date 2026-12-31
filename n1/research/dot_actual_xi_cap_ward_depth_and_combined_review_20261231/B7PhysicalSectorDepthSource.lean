import PhysicalSector.Root
import B7FilledDepthIndexSource

/-! Alternate sufficient receiver for the same literal original physical
sector. This factors the existing construct body at FilledCells and
uses the index-corrected filled producer; no old hypothesis or final
statement is replaced. Source-only candidate, not compiled. -/

noncomputable section
open Filter MeasureTheory GoT GoT.Theory LatticeGap LatticeGap.Xi Function LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct

namespace PhysicalSector

theorem construct_of_filled (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (g : Grid D) (l : WordData P op D X n o)
    (filled0 : FilledCells D)
    (after : Estimates P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)), ∃ s d G S ξ,
      Conclusion E (auxOf X t) s d G S ξ := by
  have filled : Ordered.FilledCellsO (o.notes D) :=
    ordered_filled g.pos l.contact.zero filled0
  obtain ⟨G, sw, sm, facts⟩ := functions_of_words choice g l filled
  have p := after.points G sw sm
  have f := facts p
  obtain ⟨t, chosen, named, supplied⟩ := limits_of_words choice g l filled sw p f
  have z := inputs_of_facts (P := withLimit P t) choice g (l.withLimit t) filled sw (p.withLimit t)
    ⟨f.points, f.trans, f.rot, f.der, f.refl, f.bound⟩ chosen named supplied
    (after.limit G sw sm t chosen named supplied)
  exact ⟨t, ⟨opsOf op, G⟩, exact_sector z (l.withLimit t).pair (after.tests G sw sm)⟩

theorem construct_depth (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (g : Grid D) (l : WordData P op D X n o)
    {u : ℕ → ℕ → ℝ} (lower : VacuumLower (tr := P.tr) u) (sources : XuGap.Filled.CellSourcesDepth D u)
    (after : Estimates P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)), ∃ s d G S ξ,
      Conclusion E (auxOf X t) s d G S ξ := by
  exact construct_of_filled P op D X n o choice g l
    (XuGap.Filled.cell_bound_depth D u lower sources) after

def SourcesDepth (tr : Trajectory) (w : ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Programme) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    BoundsSplit.massless P.tr = BoundsSplit.massless (tr.sub p c hp hc) ∧
    ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ WordData P op D X n o ∧
      XuGap.Filled.CellSourcesDepth D (fun i N => w (p i) (c N)) ∧ Estimates P op X n o

theorem Sources.depth {tr : Trajectory} {w : ℕ → ℕ → ℝ}
    (h : Sources tr w) : SourcesDepth tr w := by
  obtain ⟨P,p,c,hp,hc,e,op,D,X,n,o,ha,data,cells,estimates⟩ := h
  exact ⟨P,p,c,hp,hc,e,op,D,X,n,o,ha,data,
    XuGap.Filled.CellSources.depth D (fun i N => w (p i) (c N)) cells,estimates⟩

theorem obtain_trajectory_depth {tr : Trajectory} {w : ℕ → ℕ → ℝ} {j l : ℕ}
    (lat : ExplicitLattice tr j l) (ch : Energy.Choice tr)
    (lower : VacuumLower (tr := tr) w) (h : SourcesDepth tr w) : Obtained tr w j l := by
  obtain ⟨P, p, c, hp, hc, e, op, D, X, n, o, ha, data, cells, estimates⟩ := h
  have g : ExplicitLattice P.tr j l := ExplicitLattice.of_massless e (lat.sub hp hc)
  have b := vacuum_same e (vacuum_sub lower hp hc)
  obtain ⟨t, E, s, d, G, S, ξ, r⟩ :=
    construct_depth P op D X n o (choice_of_massless e (ch.sub hp hc)) (g.grid ha) data b cells estimates
  have mp := hp.comp s.hp
  have mc := hc.comp s.hc
  have z : ExplicitLattice (BoundsSplit.massless tr) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  have y : Energy.Choice (BoundsSplit.massless tr) := ⟨ch.ratio, ch.energy⟩
  have x : VacuumLower (tr := BoundsSplit.massless tr) w := lower
  exact ⟨p ∘ s.p, c ∘ s.c, mp, mc, z.sub mp mc, y.sub mp mc, vacuum_sub x mp mc,
    withLimit P t, E, auxOf X t, s, congrArg (fun tr : Trajectory => tr.sub s.p s.c s.hp s.hc) e,
    d, G, S, ξ, r⟩

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}

def SupplyDepth (u : Bare fam) (x : ℝ) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr x).sub p c hp hc) →
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
      (fun i N => u.disk.w x (p i) (c N)) →
    SourcesDepth ((fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N))

theorem Supply.depth {x : ℝ} (h : Supply u x) : SupplyDepth u x := by
  intro p c hp hc choice lower
  exact Sources.depth (h p c hp hc choice lower)

theorem from_estimates_depth (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi) (h : Prices u l K C₁)
    (a : ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, SupplyDepth u δ) :
    Selected u j l h0 hI := by
  obtain ⟨c, hc, e⟩ := interval lat hK h0 hI h
    (Q := fun _ δ => SupplyDepth u δ) (fun _ => a)
  refine ⟨c, hc, ?_⟩
  filter_upwards [e] with δ ⟨hd, ok, p, hp, choice, lower⟩
  exact ⟨hd, p, hp, choice, lower, obtain_trajectory_depth ((lat.explicit δ).sub hp hc) choice lower
    (ok 0 p c hp hc choice lower)⟩

def ClaimDepth : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ},
    Energy.Lattices fam j l → 0 < K → ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi),
    Prices u l K C₁ → (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, SupplyDepth u δ) →
    Selected u j l h0 hI ∧ FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem reduction_depth : ClaimDepth := by
  intro fam u j l K C₁ lat hK h0 hI h a
  have s := from_estimates_depth lat hK h0 hI h a
  obtain ⟨_, _, _, _, _, _, _, _, _, r⟩ := s.one
  exact ⟨s, s.family, r.targets⟩

#print axioms PhysicalSector.construct_of_filled
#print axioms PhysicalSector.construct_depth
#print axioms PhysicalSector.SourcesDepth
#print axioms PhysicalSector.Sources.depth
#print axioms PhysicalSector.obtain_trajectory_depth
#print axioms PhysicalSector.SupplyDepth
#print axioms PhysicalSector.Supply.depth
#print axioms PhysicalSector.from_estimates_depth
#print axioms PhysicalSector.ClaimDepth
#print axioms PhysicalSector.reduction_depth

end PhysicalSector

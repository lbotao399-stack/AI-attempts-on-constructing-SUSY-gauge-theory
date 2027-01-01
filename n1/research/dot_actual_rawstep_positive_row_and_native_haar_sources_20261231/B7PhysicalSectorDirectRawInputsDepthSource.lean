import B7PhysicalSectorDepthSource
import B7FilledDirectRawInputsDepthSource

/-! Alternate sufficient receiver for the same literal original physical
sector. This factors the existing construct body at FilledCells and
uses the index-corrected filled producer; no old hypothesis or final
statement is replaced. Source-only candidate, not compiled. -/

noncomputable section
open Filter MeasureTheory GoT GoT.Theory LatticeGap LatticeGap.Xi Function LatticeDag
open LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.NameList LatticeDag.Construct

namespace PhysicalSector

theorem construct_inputs_depth (P : Programme) (op : Selection P.R → Moves) (D : Notes P.tr)
    (X : Xi.Auxiliary P) (n : Names) (o : Ordered.Fields P)
    (choice : Energy.Choice P.tr) (g : Grid D) (l : WordData P op D X n o)
    {u : ℕ → ℕ → ℝ} (lower : VacuumLower (tr := P.tr) u) (sources : XuGap.Filled.CellInputsDepth D u)
    (after : Estimates P op X n o) :
    ∃ (t : Selection P.R → Mixture) (E : Euclid (withLimit P t)), ∃ s d G S ξ,
      Conclusion E (auxOf X t) s d G S ξ := by
  exact construct_of_filled P op D X n o choice g l
    (XuGap.Filled.cell_bound_inputs_depth D u lower sources) after

def SourcesInputsDepth (tr : Trajectory) (w : ℕ → ℕ → ℝ) : Prop :=
  ∃ (P : Programme) (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    BoundsSplit.massless P.tr = BoundsSplit.massless (tr.sub p c hp hc) ∧
    ∃ op D X n o, (∃ r : ℕ, D.a₀ = 1 / (32 * 3 ^ r)) ∧ WordData P op D X n o ∧
      XuGap.Filled.CellInputsDepth D (fun i N => w (p i) (c N)) ∧ Estimates P op X n o

theorem SourcesDepth.inputs {tr : Trajectory} {w : ℕ → ℕ → ℝ}
    (h : SourcesDepth tr w) : SourcesInputsDepth tr w := by
  obtain ⟨P,p,c,hp,hc,e,op,D,X,n,o,ha,data,cells,estimates⟩ := h
  exact ⟨P,p,c,hp,hc,e,op,D,X,n,o,ha,data,
    XuGap.Filled.CellSourcesDepth.inputs D (fun i N => w (p i) (c N)) cells,estimates⟩

theorem obtain_trajectory_inputs_depth {tr : Trajectory} {w : ℕ → ℕ → ℝ} {j l : ℕ}
    (lat : ExplicitLattice tr j l) (ch : Energy.Choice tr)
    (lower : VacuumLower (tr := tr) w) (h : SourcesInputsDepth tr w) : Obtained tr w j l := by
  obtain ⟨P, p, c, hp, hc, e, op, D, X, n, o, ha, data, cells, estimates⟩ := h
  have g : ExplicitLattice P.tr j l := ExplicitLattice.of_massless e (lat.sub hp hc)
  have b := vacuum_same e (vacuum_sub lower hp hc)
  obtain ⟨t, E, s, d, G, S, ξ, r⟩ :=
    construct_inputs_depth P op D X n o (choice_of_massless e (ch.sub hp hc)) (g.grid ha) data b cells estimates
  have mp := hp.comp s.hp
  have mc := hc.comp s.hc
  have z : ExplicitLattice (BoundsSplit.massless tr) j l := ⟨lat.pos, lat.spacing, lat.side⟩
  have y : Energy.Choice (BoundsSplit.massless tr) := ⟨ch.ratio, ch.energy⟩
  have x : VacuumLower (tr := BoundsSplit.massless tr) w := lower
  exact ⟨p ∘ s.p, c ∘ s.c, mp, mc, z.sub mp mc, y.sub mp mc, vacuum_sub x mp mc,
    withLimit P t, E, auxOf X t, s, congrArg (fun tr : Trajectory => tr.sub s.p s.c s.hp s.hc) e,
    d, G, S, ξ, r⟩

variable {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ}

def SupplyInputsDepth (u : Bare fam) (x : ℝ) : Prop :=
  ∀ (p c : ℕ → ℕ) (hp : StrictMono p) (hc : StrictMono c),
    Energy.Choice ((fam.tr x).sub p c hp hc) →
    BoundsSplit.VacuumLower (tr := (fam.tr x).sub p c hp hc)
      (fun i N => u.disk.w x (p i) (c N)) →
    SourcesInputsDepth ((fam.tr x).sub p c hp hc) (fun i N => u.disk.w x (p i) (c N))

theorem SupplyDepth.inputs {x : ℝ} (h : SupplyDepth u x) : SupplyInputsDepth u x := by
  intro p c hp hc choice lower
  exact SourcesDepth.inputs (h p c hp hc choice lower)

theorem from_estimates_inputs_depth (lat : Energy.Lattices fam j l) (hK : 0 < K)
    (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi) (h : Prices u l K C₁)
    (a : ∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, SupplyInputsDepth u δ) :
    Selected u j l h0 hI := by
  obtain ⟨c, hc, e⟩ := interval lat hK h0 hI h
    (Q := fun _ δ => SupplyInputsDepth u δ) (fun _ => a)
  refine ⟨c, hc, ?_⟩
  filter_upwards [e] with δ ⟨hd, ok, p, hp, choice, lower⟩
  exact ⟨hd, p, hp, choice, lower, obtain_trajectory_inputs_depth ((lat.explicit δ).sub hp hc) choice lower
    (ok 0 p c hp hc choice lower)⟩

def ClaimInputsDepth : Prop :=
  ∀ {fam : CouplingFamily} {u : Bare fam} {j l K : ℕ} {C₁ : ℝ},
    Energy.Lattices fam j l → 0 < K → ∀ (h0 : 0 < C₁) (hI : fam.lo + C₁ < fam.hi),
    Prices u l K C₁ → (∀ᵐ δ ∂volume.restrict (Energy.cut fam h0 hI).I, SupplyInputsDepth u δ) →
    Selected u j l h0 hI ∧ FinalAE ∧ Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final

theorem reduction_inputs_depth : ClaimInputsDepth := by
  intro fam u j l K C₁ lat hK h0 hI h a
  have s := from_estimates_inputs_depth lat hK h0 hI h a
  obtain ⟨_, _, _, _, _, _, _, _, _, r⟩ := s.one
  exact ⟨s, s.family, r.targets⟩

#print axioms PhysicalSector.construct_inputs_depth
#print axioms PhysicalSector.SourcesInputsDepth
#print axioms PhysicalSector.SourcesDepth.inputs
#print axioms PhysicalSector.obtain_trajectory_inputs_depth
#print axioms PhysicalSector.SupplyInputsDepth
#print axioms PhysicalSector.SupplyDepth.inputs
#print axioms PhysicalSector.from_estimates_inputs_depth
#print axioms PhysicalSector.ClaimInputsDepth
#print axioms PhysicalSector.reduction_inputs_depth

end PhysicalSector

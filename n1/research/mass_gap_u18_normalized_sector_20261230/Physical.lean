import PhysicalSector.Exact

/-! The same conclusion at exact zero mass. The programme in this
witness may have nonzero residual masses. -/
noncomputable section
open MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
namespace PhysicalSector

def OnTrajectory (tr : Trajectory) : Prop :=
  ∃ (P : Programme) (E : FieldNodes.Euclid P) (X : Auxiliary P) (s : Selection P.R),
    (BoundsSplit.massless P.tr).sub s.p s.c s.hp s.hc = tr ∧
    ∃ d G S ξ, Conclusion E X s d G S ξ

/-- All spectral statements are made with the same model and the
same energy generator. The witness of odd content belongs to the
cyclic space of local vectors in Gap. -/
structure PureGap (T : Theory) : Prop where
  sym : SYM T
  good : Good T
  pure : SectorPurity.Extreme T
  nonfree : Nonfree T
  running : LogRunning T
  injective : FieldInjective T
  chart : ∃ (ξ w : ℂ) (M : Ward.Model T), ξ ≠ 0 ∧ Reading T ξ w ∧ Matched M ξ w ∧
    Direct M

/-- The optimal threshold and the Weyl sequence are further consequences
on this same model. The direct measured implication already gives both
spectral conclusions and the energy bound without optimizing. -/
theorem PureGap.optimal {T : Theory} (h : PureGap T) :
    ∃ (ξ w : ℂ) (M : Ward.Model T), ξ ≠ 0 ∧ Reading T ξ w ∧ Matched M ξ w ∧
      Direct M ∧ Gap T M := by
  obtain ⟨ξ, w, M, ne, r, a, d⟩ := h.chart
  exact ⟨ξ, w, M, ne, r, a, d, gap h.sym M a⟩

theorem OnTrajectory.exact {tr : Trajectory} (h : OnTrajectory tr) :
    tr.Massless ∧ ∃ (R : Renormalization tr) (v : Vacua),
      IsLatticeLimit R v ∧ Typical R v ∧
      (∀ᵐ l ∂v.μ, PureGap (v.T l)) ∧ ∃ l, PureGap (v.T l) := by
  obtain ⟨P, E, X, s, rfl, d, G, S, ξ, r⟩ := h
  haveI := d.prob
  have a : ∀ᵐ l ∂d.μ, PureGap (d.F l).theory := by
    filter_upwards [r.interacting] with l hl
    obtain ⟨w, hw, M, m, data⟩ := hl.physical.chart
    exact ⟨hl.physical.sym, hl.physical.good, hl.physical.pure, hl.nonfree, hl.running,
      hl.injective, ξ, w, M, r.nonzero, hw, m, data⟩
  exact ⟨fun _ _ => rfl, _, family P s d G, r.zero_lattice, r.zero_typical, a, a.exists⟩

theorem OnTrajectory.targets {tr : Trajectory} (h : OnTrajectory tr) :
    Existence ∧ FinalNonfree ∧ FinalMassless ∧ Final := by
  obtain ⟨m, R, v, hv, _, a, _⟩ := h.exact
  have hm : FinalMassless := ⟨tr, R, v, m, hv, a.mono fun _ g => g.good⟩
  exact ⟨⟨tr, R, v, hv, a.mono fun _ g => ⟨g.sym, g.good.no_number⟩⟩,
    ⟨tr, R, v, hv, a.mono fun _ g => ⟨g.good, g.nonfree⟩⟩, hm, hm.final⟩

#print axioms PhysicalSector.OnTrajectory
#print axioms PhysicalSector.PureGap
#print axioms PhysicalSector.PureGap.optimal
#print axioms PhysicalSector.OnTrajectory.exact
#print axioms PhysicalSector.OnTrajectory.targets
end PhysicalSector

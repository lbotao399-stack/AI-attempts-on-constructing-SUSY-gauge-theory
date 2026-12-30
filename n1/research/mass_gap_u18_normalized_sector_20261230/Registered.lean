import PhysicalSector.OpenBuild

/-! Retain the actual inserted pair and its chart, the selected
decomposition and all lattice identifications. No mixed interaction or
mixed moment estimates are needed for this conclusion. -/
noncomputable section
open MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes
open LatticeDag.NameList LatticeDag.BoundsSplit
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped InnerProductSpace
namespace PhysicalSector

variable {P : Programme} {E : Euclid P} {D : Notes P.tr}
    {X : Xi.Auxiliary P} {n : Names} {o : Ordered.Fields P}

/-- Equality follows from the actual upper bound and the free
comparison in all weights. -/
theorem dimensions (h : Inputs P E D X n o) (s : Selection P.R) :
    ∀ k, freeM.d k + Module.finrank ℂ ↥(freeNull ⊓ Label.dim k) =
      Module.finrank ℂ (Label.dim k) := by
  obtain ⟨_, nl, _⟩ := physical_nodes h
  have f := lattice_facts h
  obtain ⟨F⟩ := h.frames s
  exact free_count_equal (E := E) s (built f Recon.closedLeaves h.chosen s)
    F nl (field_equations h)

structure MeasuredVacuum (T : Theory) (ξ : ℂ) : Prop where
  sym : SYM T
  good : Good T
  pure : SectorPurity.Extreme T
  injective : FieldInjective T
  odd : ∃ v ∈ T.localVectors, v ≠ 0 ∧ GoT.lo T (-1) v = -v ∧
    ⟪(T.Ω : T.H), (v : T.H)⟫_ℂ = 0
  chart : ∃ w, Reading T ξ w ∧ ∃ M : Ward.Model T, Matched M ξ w ∧ Direct M

def Registered (tr : Trajectory) : Prop :=
  ∃ (P : Programme) (E : Euclid P) (X : Xi.Auxiliary P) (s : Selection P.R),
    (BoundsSplit.massless P.tr).sub s.p s.c s.hp s.hc = tr ∧
    ∃ d G S ξ, Result E X s d G S ξ ∧
      LimitIs ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) s.S ∧
      IsLatticeLimit ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) (family P s d G) ∧
      (∀ k, freeM.d k + Module.finrank ℂ ↥(freeNull ⊓ Label.dim k) =
        Module.finrank ℂ (Label.dim k)) ∧
      ∀ᵐ a ∂d.μ, MeasuredVacuum (d.F a).theory ξ

theorem register (h : Inputs P E D X n o) (s : Selection P.R) (a : PairAt X s) :
    Registered ((BoundsSplit.massless P.tr).sub s.p s.c s.hp s.hc) := by
  obtain ⟨d, G, S, ξ, r⟩ := application h s a
  obtain ⟨_, _, fields, _⟩ := physical_nodes h
  have ze : Ordered.atZero X.R0 = D.R := Ordered.atZero_eq h.renorm.atZero
  refine ⟨P, E, X, s, rfl, d, G, S, ξ, r, ?_, ?_, dimensions h s, ?_⟩
  · rw [ze]; exact massless_limit h s
  · rw [ze]; exact massless_lattice h s r.lattice
  filter_upwards [r.full, fields s r.zero d r.decomposition] with l u f
  exact ⟨u.sym, u.good, u.pure, f.2, odd_local u.sym, u.chart⟩

theorem Registered.exact {tr : Trajectory} (h : Registered tr) :
    tr.Massless ∧ ∃ (R : Renormalization tr) (v : Vacua) (ξ : ℂ),
      IsLatticeLimit R v ∧ ξ ≠ 0 ∧
      (∀ᵐ a ∂v.μ, MeasuredVacuum (v.T a) ξ) ∧ ∃ a, MeasuredVacuum (v.T a) ξ := by
  obtain ⟨P, E, X, s, rfl, d, G, S, ξ, r, _, lim, _, full⟩ := h
  haveI := d.prob
  exact ⟨fun _ _ => rfl, _, family P s d G, ξ, lim, r.nonzero, full, full.exists⟩

theorem Registered.targets {tr : Trajectory} (h : Registered tr) :
    Existence ∧ FinalMassless ∧ Final := by
  obtain ⟨m, R, v, _, lim, _, f, _⟩ := h.exact
  have a : FinalMassless := ⟨tr, R, v, m, lim, f.mono fun _ g => g.good⟩
  exact ⟨⟨tr, R, v, lim, f.mono fun _ g => ⟨g.sym, g.good.no_number⟩⟩, a, a.final⟩

#print axioms PhysicalSector.dimensions
#print axioms PhysicalSector.MeasuredVacuum
#print axioms PhysicalSector.Registered
#print axioms PhysicalSector.register
#print axioms PhysicalSector.Registered.exact
#print axioms PhysicalSector.Registered.targets
end PhysicalSector

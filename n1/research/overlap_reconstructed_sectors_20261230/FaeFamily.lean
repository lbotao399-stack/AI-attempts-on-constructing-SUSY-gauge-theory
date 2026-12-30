import FaeRestore

/-!
# A common family retains geometry and the original two-sided rate
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open scoped NNReal ENNReal
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors
open TopologicalSpace
open LatticeDag.Split LatticeDag.Construct LatticeDag.BoundsSplit ReconstructedSectors
namespace SourcedLimits
variable {T : Theory}

theorem extend_family (fam : CouplingFamily) (w : ℝ → Trajectory)
    (h : ∀ x, massless (w x) = massless (fam.tr x)) :
    ∃ g : CouplingFamily, g.lo = fam.lo ∧ g.hi = fam.hi ∧ g.tr = w := by
  have a (x : ℝ) : (w x).a = (fam.tr x).a := by
    have u := congrArg Trajectory.a (h x)
    exact u
  have s (x : ℝ) : (w x).side = (fam.tr x).side := by
    have u := congrArg Trajectory.side (h x)
    exact u
  have b (x : ℝ) : (w x).β = (fam.tr x).β := by
    have u := congrArg Trajectory.β (h x)
    exact u
  refine ⟨⟨fam.lo,fam.hi,fam.lt,w,?_,?_,?_⟩,rfl,rfl,rfl⟩
  · exact fun x y => (a x).trans ((fam.a_common x y).trans (a y).symm)
  · exact fun x y => (s x).trans ((fam.side_common x y).trans (s y).symm)
  obtain ⟨c,hc,C,r⟩ := fam.rate
  refine ⟨c,hc,C,fun i N x hx y hy e => ?_⟩
  rw [b x,b y]
  exact r i N x hx y hy e

theorem interval_of_grid (fam : CouplingFamily)
    (h : ∀ᵐ δ ∂volume.restrict fam.I, Thinning (Retuned OnGrid) (fam.tr δ)) :
    Interval fam := by
  have a (δ : ℝ) : ∃ t, massless t = massless (fam.tr δ) ∧
      (Thinning (Retuned OnGrid) (fam.tr δ) → Thinning OnGrid t) := by
    by_cases u : Thinning (Retuned OnGrid) (fam.tr δ)
    · obtain ⟨t,e,p⟩ := (transport _ _).mp u
      exact ⟨t,e,fun _ => p⟩
    exact ⟨_,rfl,fun p => (u p).elim⟩
  choose w r v using a
  obtain ⟨g,i,j,e⟩ := extend_family fam w r
  refine ⟨g,i,j,?_,?_⟩
  · rw [e]
    exact r
  have d : g.I = fam.I := by rw [CouplingFamily.I,i,j]
  rw [d,e]
  exact h.mono v

theorem family_ae : FamilyClaimAE := by
  intro fam h
  have u := interval_of_grid fam h
  refine ⟨u,?_⟩
  obtain ⟨g,_,_,_,a⟩ := u
  have b : LatticeGap.FinalAE := by
    refine ⟨g,?_⟩
    filter_upwards [a] with δ hδ
    obtain ⟨p,c,hp,hc,R,v,k,l⟩ := hδ
    exact ⟨p,c,hp,hc,R,v,k,l.mono fun _ r => r.2.2.2⟩
  have nz : volume.restrict g.I ≠ 0 := by
    simp [Measure.restrict_eq_zero,Real.volume_Icc,g.lt]
  letI : NeBot (ae (volume.restrict g.I)) := ae_neBot.2 nz
  obtain ⟨δ,p,c,hp,hc,R,v,k,l⟩ := a.exists
  exact ⟨b,⟨_,R,v,k,l.mono fun _ r => ⟨r.2.1,r.2.2.1⟩⟩,b.final⟩

#print axioms SourcedLimits.extend_family
#print axioms SourcedLimits.interval_of_grid
#print axioms SourcedLimits.family_ae
end SourcedLimits

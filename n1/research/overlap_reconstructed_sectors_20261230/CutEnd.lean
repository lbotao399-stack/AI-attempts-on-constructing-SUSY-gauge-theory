import CutClaim
import ResEnd
import RowEnd

/-!
# The selected vacuum result using finite measurements in a single central resolution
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
namespace ReconstructedSectors
variable {T : Theory}

theorem finite_strong : FiniteStrongClaim := by
  intro tr R s G o M b n y C
  constructor
  · rintro ⟨F,W,a,_,_,e⟩
    exact (scalar_criterion b.spaces b.fields a.1.1).mpr (e.mono fun _ t => t.2.2.1)
  intro j
  obtain ⟨a,c,m,u,t,k,p,q,V,ξ,w,z⟩ := y
  have l : LabelClauses M.T := ⟨b.spaces,b.rotations,a,m,u,k,p⟩
  have h : Operators M.T := ⟨b.fields,b.locality,b.relativity,c,t⟩
  obtain ⟨F,f,d⟩ := charged b.spaces b.rotations h C
  have g := read s b n f
  obtain ⟨W,v⟩ := g.2.2.2.1
  refine ⟨F,W,g,d,v,?_⟩
  let S : ∀ i j, M.T.ShortDistance i j := fun i j => Classical.choice (q i j)
  have e := series b.spaces b.rotations h (family C F) d S V ξ w
  have num : ∀ᵐ x ∂C.μ, NoNumber (F x).theory :=
    (scalar_criterion b.spaces b.fields f.1).mp j
  change ∀ᵐ x ∂C.μ, Operators (F x).theory ∧ VacuumUnique (F x).theory ∧
    MatchesSeries (family C F) S x ∧ ∃ U : (F x).theory.ShortDistance 6 6,
      U.c = V.c ∧ U.D = V.D ∧ LatticeGap.RingAt (F x).theory U ξ at e
  filter_upwards [g.2.2.2.2,num,e] with x ex nx s
  obtain ⟨hx,vx,all,U,_,_,r⟩ := s
  have lx := l.sector (F x)
  have exps (i j) : Nonempty ((F x).theory.ShortDistance i j) := by
    obtain ⟨Z,_,_⟩ := all i j
    exact ⟨Z⟩
  have hy := sym_of_clauses lx hx vx (injectivity hx.fields nx) exps ⟨U,r.relation⟩
    (valueSquared _ lx hx vx U ξ r z)
  exact ⟨ex,hy,nx,ex.1,nx,lx.charges.a_pos,hx.charges,gapOfTheory _ hy⟩

theorem at_selection : AtSelectionClaim := by
  intro P E a f s M b y C t
  have n (k : ℕ) : Module.finrank ℂ ↥(LinearMap.ker M.read ⊓ Label.dim k) ≤
      Module.finrank ℂ ↥(freeNull ⊓ Label.dim k) := by
    rw [b.ker]
    exact null_bound a.points f s k
  have d := (finite_strong s b n y C).mpr t
  refine ⟨d,?_⟩
  obtain ⟨F,W,_,_,e,i⟩ := d
  have r : LatticeGap.Existence :=
    ⟨_,P.R.sub s.p s.c s.hp s.hc,asVacua M C F W,e,i.mono fun _ x => ⟨x.2.1,x.2.2.1⟩⟩
  exact ⟨r,LatticeGap.final_of_existence r⟩

#print axioms ReconstructedSectors.finite_strong
#print axioms ReconstructedSectors.at_selection
end ReconstructedSectors

import FaeFill
import FaeClaim

/-!
# Thinning commutes with the choice of a residual mass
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

theorem trajectory_eq {t v : Trajectory} (h : massless t = massless v) (hm : t.m = v.m) :
    t = v := by
  cases t
  cases v
  cases h
  cases hm
  rfl

theorem restore_mass {t v : Trajectory} {p c : ℕ → ℕ} {hp : StrictMono p} {hc : StrictMono c}
    (e : massless v = massless (t.sub p c hp hc)) :
    ∃ u : Trajectory, massless u = massless t ∧ u.sub p c hp hc = v := by
  have h (K : ℕ) (i : ℕ) :
      Tendsto (fun N => v.m i N / t.a (c N) * t.β (p i) (c N) ^ K) atTop (𝓝 0) := by
    change Tendsto (fun N => v.m i N / (massless (t.sub p c hp hc)).a N *
      (massless (t.sub p c hp hc)).β i N ^ K) atTop (𝓝 0)
    rw [← e]
    exact v.m_lim i K
  let u : Trajectory :=
    { t with
      m := fillMass p c v.m
      m_nonneg := fillMass_nonneg hp hc v.m v.m_nonneg
      m_lim := fun i K => fillMass_limit hp hc v.m t K (h K) i }
  refine ⟨u,rfl,?_⟩
  exact trajectory_eq e.symm (funext fun i => funext fun N => fillMass_at hp hc v.m i N)

theorem transport : TransportClaim := by
  intro P t
  constructor
  · rintro ⟨p,c,hp,hc,v,e,a⟩
    obtain ⟨u,b,h⟩ := restore_mass e
    exact ⟨u,b,p,c,hp,hc,h.symm ▸ a⟩
  rintro ⟨u,b,p,c,hp,hc,a⟩
  exact ⟨p,c,hp,hc,u.sub p c hp hc,congrArg (fun v : Trajectory => v.sub p c hp hc) b,a⟩

#print axioms SourcedLimits.trajectory_eq
#print axioms SourcedLimits.restore_mass
#print axioms SourcedLimits.transport
end SourcedLimits

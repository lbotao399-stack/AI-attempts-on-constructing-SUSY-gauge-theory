import HspShift

/-!
# Subtract the same vacuum multiple on the whole space and every fibre
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {T : Theory} {D : Decomposition T}
variable {v : T.H} {w : ∀ x, (D.F x).H}

theorem remove_mean (u : Approx D v w) (c : ℂ) :
    Approx D (v - c • (T.Ω : T.H)) (fun a => w a - c • ((D.F a).Ω : (D.F a).H)) := by
  obtain ⟨X,p,r,rx⟩ := u
  obtain ⟨Y,q,s,sx⟩ := vacuum_approx (D := D)
  refine ⟨fun n => X n - c • Y n,
    fun n => (cpt T).sub_mem (p n) ((cpt T).smul_mem c (q n)),?_,?_⟩
  · simpa only [pkt,map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower] using
      r.sub (s.const_smul c)
  filter_upwards [rx,sx] with a x y
  simpa only [pkt,map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower] using
    x.sub (y.const_smul c)

#print axioms SectorMoments.remove_mean
end SectorMoments

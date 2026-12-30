import SiSector
import PuEnd
import GaEnd

/-!
# The one-field clustering limit on a pure Hilbert space
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

variable {c : ℂ}

theorem pure_cluster (r : PureValue T c) : SectorPurity.Cluster T := by
  obtain ⟨s,a,n,u,_⟩ := r
  have k := (SectorPurity.purity s a n).2.2.2
  exact k.2.mp (k.1.mp u)

theorem translated (s : Seed T) (V : T.L) (f : Test) (x : E4) (v : T.U.smooth) :
    shifted T (T.field V f) x v = T.field V (Deriv.tr x f) v := by
  simpa only [word,translateWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one] using transport_shift s x [(V,f)] v

theorem far_field (r : PureValue T c) (V : T.L) {f : Test} (h : HasCompactSupport f)
    (v : T.U.smooth) (w : T.H) :
    Tendsto (fun t => ⟪w,(T.field V (Deriv.tr (MixedVacuum.ray t) f) v : T.H)⟫_ℂ) atTop
      (𝓝 (⟪(T.Ω : T.H),(T.field V f T.Ω : T.H)⟫_ℂ * ⟪w,(v : T.H)⟫_ℂ)) := by
  have k := pure_cluster r _ (field_poly T V f h) MixedVacuum.ray_escape v w
  simp_rw [translated r.1] at k
  exact k

#print axioms SectorSign.pure_cluster
#print axioms SectorSign.translated
#print axioms SectorSign.far_field
end SectorSign

import SzStrongClaim
import SzSpacelike

/-!
# One nontrivial escaping family already determines the bounded lift
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

theorem detect : Detect := by
  intro T s a E e A p ι F n X h Y
  constructor
  · intro q B _ B' _
    exact weak_limit s a h e p q (B T.Ω) (B' T.Ω)
  · intro r
    obtain ⟨Z,q⟩ := lift_exists s a e p
    have f : (fun v => Y v) = fun v => Z v := by
      apply maps s Y.continuous Z.continuous
      intro B b
      apply total s
      intro B' b'
      exact tendsto_nhds_unique (r B b B' b') (weak_limit s a h e p q (B T.Ω) (B' T.Ω))
    have u : Y = Z := ContinuousLinearMap.ext (congrFun f)
    exact u.symm ▸ q

#print axioms SectorLimit.detect
end SectorLimit

import ChVReconstruction
import ChVCoordinates
import ChVAe

/-!
# Equation (6) from indicator tests and a common dense set
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

theorem fibers : FiberClaim := by
  intro T s g d u b r E p z q B D j Λ inst μ φ J w a n V c
  obtain ⟨k,m⟩ := integral_moment s g p q a V
  have h := points s g d u b r E p z q B D j V c
  constructor
  · intro S l x hx
    rw [(h T.Ω T.Ω s.vacuum_trans s.vacuum_trans).2 S l x hx]
    have t := m univ MeasurableSet.univ
    rwa [a.full,setIntegral_univ] at t
  · intro F e
    have y (A : Set Λ) (hA : MeasurableSet A) (x : Fin n → E4)
        (hx : Function.Injective x) :
        ∫ t in A, F t x ∂μ = ∫ t in A, ∏ i, φ (V i) t ∂μ := by
      have z0 := (h (w A) T.Ω (a.indicator A hA).1 s.vacuum_trans).2 _
        (e.reconstruction A hA) x hx
      exact z0.trans (m A hA)
    exact ⟨y,fiber_eq e.regular e.integral k y⟩

#print axioms ChiralValues.fibers
end ChiralValues

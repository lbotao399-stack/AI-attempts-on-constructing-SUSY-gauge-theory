import CyMomentClaim
import ChVEnd

/-!
# The canonical measurable kernels exist and test all measurable sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

theorem equations (s : Seed T) (a : Graded T) (d : ChargeLift.Data T) (u : T.a ≠ 0)
    (b : EnergyBound T) (r : Spin T) {E : T.H → T.U.smooth} (p : Projection T E)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} (q : Values T E z)
    {B : T.U.BorelCalculus} {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} (j : Realizes B D)
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {φ : T.L → X → ℂ} {J : T.H → X → ℂ} {w : Set X → T.H}
    (l : Coordinates T μ z φ J w) : Equations T μ D φ w := by
  intro n V c
  have h := ChiralValues.points s a d u b r E p z q B D j V c
  refine ⟨?_,(h T.Ω T.Ω s.vacuum_trans s.vacuum_trans).1,
    ChiralValues.fibers s a d u b r E p z q B D j μ φ J w l V c⟩
  obtain ⟨k,m⟩ := ChiralValues.integral_moment s a p q l V
  refine ⟨Eventually.of_forall fun _ => continuousOn_const,fun _ _ => k,?_⟩
  intro A ha
  refine ⟨continuousOn_const,?_⟩
  intro x hx
  have hA := h (w A) T.Ω (l.indicator A ha).1 s.vacuum_trans
  obtain ⟨F,t⟩ := hA.1
  have e := (hA.2 F t x (fun i j e => hx (congrArg (· 0) e))).trans (m A ha)
  rw [← e]
  exact t.2 x hx

#print axioms CyclicSpectrum.equations
end CyclicSpectrum

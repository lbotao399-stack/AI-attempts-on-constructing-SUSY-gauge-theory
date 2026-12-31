import HeldChart.Observed

/-! An integral over physical observations in the moving normalized complex Gaussian law. The real position in the payload is the current position. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set

variable {J ι E : Type} [Fintype J] [Fintype ι] [DecidableEq J] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (coord : J × Fin 3 ≃ ι) (s : Finset J) (u : E) (U : E → J → SU2)
    (a : E → J → Fin 3 → ℝ) {g : ℝ} {S : Set (ι → ℝ)}
    {K : ℕ} {t D B C R : ℝ}

variable (hg : 0 < g) (hc : ∀ i, ContinuousAt (fun w => U w i) u)

open MagneticGrid GroupedPaths
variable (A : E → Matrix ι ι ℝ) (β : ℂ)
    (hp : (A u).PosDef) (re : 0 < β.re)

def live (g : ℝ) (f : S → E → (ι → ℝ) → ℂ) (w : E) (y : ι → ℝ) :=
  clipped S (fun _ : Unit => fun z => f z w y) ()
    (decode coord s u U a g (inputs coord s U a g w y))

def physical (g : ℝ) (f : S → E → (ι → ℝ) → ℂ) (w : E) :=
  ∫ y in observed coord s u U a g S w,
    originalJoinedDensity944 (A w)⁻¹ β y * live coord s u U a g f w y

def fixedLaw (g : ℝ) (f : S → E → (ι → ℝ) → ℂ) (z : S) (w : E) :=
  KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g)
    g (3*s.card) z w * f z w (argument coord s u U a g z w)

variable (bound : domain coord s u a g S) {w : E}
    (good : ∀ z ∈ S, active coord s g (a u) (relative u U w) z)

omit [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι] in
include hg bound good in
theorem live_value (f : S → E → (ι → ℝ) → ℂ) (z : S) :
    live coord s u U a g f w (argument coord s u U a g z w) =
      f z w (argument coord s u U a g z w) := by
  classical
  rw [live,frozen coord s u U a hg bound good z,clipped,dif_pos z.property]

include hg hp re bound good in
theorem live_eq (hS : MeasurableSet S) (f : S → E → (ι → ℝ) → ℂ) (v : Fin 0 → E) :
    physical coord s u U a A β g f w =
      ∫ z, KernelJets.reading (A u)⁻¹ β (fixedLaw coord s u U a A β g f) w v z := by
  rw [physical,observed_eq coord s u U a hg good]
  simp only [KernelJets.reading,iteratedFDeriv_zero_apply]
  exact integral coord s u U a hg bound A β hp re hS w good _
    (fun z => f z w (argument coord s u U a g z w)) (live_value coord s u U a hg bound good f)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.live
#print axioms XuGap.HeldChart.physical
#print axioms XuGap.HeldChart.fixedLaw
#print axioms XuGap.HeldChart.live_value
#print axioms XuGap.HeldChart.live_eq

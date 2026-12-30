import PairObserver.FinalView
import PairObserver.Moments
import PairObserver.Events

/-! One draw may use its own observation, inverse, cut and row comparisons. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
open MeasureTheory Finset Filter
variable {L μ γ : Type} [Fintype L] [DecidableEq L] [Fintype μ] [Fintype γ] [DecidableEq γ]
variable {p : Finset L → ℝ} {w : Finset L → μ → ℝ} {v : Finset L → ℝ}
  {R s u' V' z : ℝ} {b : Bool}

structure Reading (γ : Type) [Fintype γ] [DecidableEq γ]
    (β : ℝ) (U : Config n) (b : Bool) (p v : Finset L → ℝ)
    (w : Finset L → μ → ℝ) (m R s u' V' z : ℝ) where
  adm : gaugeDensity β U ≠ 0
  C : Catalog (centered U m) p m R
  W : Matrix γ (Slot n) ℂ
  Z : Matrix (Slot n) γ ℂ
  S : Matrix γ (Slot n) ℂ
  T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ
  x : vec (Slot n)
  y : vec (Slot n)
  f : Bands U → ℝ
  u : ℝ
  V : ℝ
  L₀ : ℝ
  M₀ : ℝ
  hu : 0 ≤ u
  hf : ∀ i, 0 ≤ f i
  hb : ∀ i, f i ≤ 1
  hc : ∀ i, f i ≤ u * level U i
  hr : ‖residual (diagonal (native U) f) Z W‖ ≤ 1
  hv : 0 ≤ V
  h : ∀ I, 0 < p I → u*‖T I‖ + hs ((C.U I-T I)*centered U m) ≤ V
  hp : ∀ I j, 0 ≤ w I j
  hj : ∀ I, 0 < p I → Nonempty (Additions (C.cell I) W (p I) (w I))
  hl : 0 ≤ L₀
  hl' : hs S*u + hs ((W-S)*centered U m) ≤ L₀
  hm₀ : 0 ≤ M₀
  hm' : ‖S‖*V + hs ((W-S)*centered U m)*R ≤ M₀
  d : u+‖Z‖*L₀ ≤ u'
  e : V+‖Z‖*M₀ ≤ V'
  k : ‖Z‖ ≤ z
  xy : ‖x‖ * ‖y‖ ≤ s
  value : ∀ I ∈ classOfSize L b, 0 < p I → |v I| ≤
    variation (native U) (outside (residual (diagonal (native U) f) Z W) (C.cell I)) x y

theorem Reading.bound (D : Reading γ β U b p v w m R s u' V' z) :
    m * sumSq b p v ≤ 12 * s^2 *
      pay 1 z u' V' (m * total p b) (Fintype.card L * total p (!b)) (extras b w) :=
  D.C.actual_view D.adm D.f D.hu D.hf D.hb D.hc D.hr D.T D.hv D.h D.hp D.hj
    D.S D.hl D.hl' D.hm₀ D.hm' D.d D.e D.k D.x D.y D.xy b v D.value

theorem Reading.or_zero (hp : ∀ i, 0 ≤ p i) (hw : 0 ≤ extras b w)
    (hm : 0 < m) (h : sumSq b p v = 0 ∨ Nonempty (Reading γ β U b p v w m R s u' V' z)) :
    m * sumSq b p v ≤ 12 * s^2 *
      pay 1 z u' V' (m * total p b) (Fintype.card L * total p (!b)) (extras b w) := by
  rcases h with t | r
  · have h₁ := total_pos hp b
    have h₂ := total_pos hp (!b)
    rw [t,mul_zero]
    unfold pay
    positivity
  obtain ⟨D⟩ := r
  exact D.bound

#print axioms PairObserver.Reading
#print axioms PairObserver.Reading.bound
#print axioms PairObserver.Reading.or_zero

end PairObserver
end

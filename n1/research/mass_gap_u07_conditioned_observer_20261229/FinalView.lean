import PairObserver.Common
import PairObserver.NativeCost

/-! A native estimate with both row comparisons. The tested kernel always uses the original rows. -/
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
variable (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
variable {L : Type} [DecidableEq L] {p : Finset L → ℝ} {R : ℝ}
  (C : Catalog (centered U m) p m R)
variable [Fintype L] {s u V : ℝ}
variable {γ μ : Type} [Fintype γ] [DecidableEq γ] [Fintype μ]
  {W : Matrix γ (Slot n) ℂ} {Z : Matrix (Slot n) γ ℂ}
  {w : Finset L → μ → ℝ} {L₀ M₀ u' V' z : ℝ}
open Finset

def band (U : Config n) (u : ℝ) (i : Bands U) : ℝ :=
  if 1 ≤ u * level U i then 1 else 0

theorem band_allowed (U : Config n) (hu : 0 ≤ u) :
    (∀ i, 0 ≤ band U u i) ∧ (∀ i, band U u i ≤ 1) ∧
      (∀ i, band U u i ≤ u * level U i) := by
  have h := fun i => mul_nonneg hu (fine_height U i)
  unfold band
  refine ⟨fun _ => ?_,fun _ => ?_,fun i => ?_⟩
  · split <;> norm_num
  · split <;> norm_num
  split
  · assumption
  exact h i

include ha in
theorem Catalog.actual_view
    (f : Bands U → ℝ) (hu : 0 ≤ u)
    (hf : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 1) (hc : ∀ i, f i ≤ u * level U i)
    (hr : ‖residual (diagonal (native U) f) Z W‖ ≤ 1)
    (T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ)
    (hv : 0 ≤ V) (h : ∀ I, 0 < p I →
      u*‖T I‖ + hs ((C.U I-T I)*centered U m) ≤ V)
    (hp : ∀ I j, 0 ≤ w I j)
    (hj : ∀ I, 0 < p I → Nonempty (Additions (C.cell I) W (p I) (w I)))
    (S : Matrix γ (Slot n) ℂ)
    (hl : 0 ≤ L₀) (hl' : hs S*u + hs ((W-S)*centered U m) ≤ L₀)
    (hm₀ : 0 ≤ M₀) (hm' : ‖S‖*V + hs ((W-S)*centered U m)*R ≤ M₀)
    (d : u+‖Z‖*L₀ ≤ u') (e : V+‖Z‖*M₀ ≤ V') (k : ‖Z‖ ≤ z)
    (x y : vec (Slot n)) (hs' : ‖x‖ * ‖y‖ ≤ s)
    (b : Bool) (v : Finset L → ℝ)
    (hv' : ∀ I ∈ classOfSize L b, 0 < p I → |v I| ≤
      variation (native U) (outside (residual (diagonal (native U) f) Z W) (C.cell I)) x y) :
    m * sumSq b p v ≤ 12 * s^2 *
      pay 1 z u' V' (m * total p b) (Fintype.card L * total p (!b)) (extras b w) := by
  have a := sea_cut ha C.mass hu hf hb hc
  let Q : Chart (native U) C (diagonal (native U) f) W Z u V w :=
    ⟨a,hr,fun I i => compare_row _ a C.mass C.mirror (T I) (h I i),hp,hj⟩
  refine Chart.common (native U) x y C Q ?_ hu hv hl hm₀ d e k hs' b hv'
  exact Chart.transplant _ C Q (multiplier _ _ a.native f)
    (multiplier _ _ (commute_adjoint _ _ a.native) f) S hl' hm'

#print axioms PairObserver.band
#print axioms PairObserver.band_allowed
#print axioms PairObserver.Catalog.actual_view

end PairObserver
end

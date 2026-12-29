import MovingEdges
import MovingTilt

/-! Local geometric and analytic inputs at one selected history.
No norm lower bound or spectral gap of the product is an input. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {n m : ℕ} {Ω : Type*} [Fintype Ω]
  (p : Site m → Site n × Ω → ℝ)
  (T : Site m → Site n × Ω → Fibre →ₗᵢ[ℂ] Fibre)

variable [NeZero n] (U : Config n) (b μ ε M r : ℝ) (Z : Site n → ℝ)

/-- The geometric and integration estimates of Concentration, History and
Angle before the trace test. Boxes, cutoffs, hot and irregular sets, and
all comparisons may depend on the entire draw. -/
structure Data where
  path_nonneg : ∀ i a, 0 ≤ p i a
  rows : ∀ i, ∑ a, p i a = 1
  columns : ∀ t, b^4 * (∑ i, ∑ o, p i (t, o)) = 1
  H : Finset (Site n)
  strong : ∀ t ∈ H, 1 ≤ r * Z t
  I : Finset (Site m)
  S : Finset (Site n)
  cover : ∀ i ∈ I, ∀ a, p i a ≠ 0 → a.1 ∈ S
  boxes : ℕ
  F : Site n → Fin boxes
  k : ℕ
  count : ∀ j, ((S \ H).filter (fun t => F t = j)).card ≤ k
  χ : Fin boxes → Fine n →ₗ[ℂ] Fine n
  fix : ∀ x t, site t (χ (F t) x) = site t x
  ν : ℝ
  small : 0 < ν
  C : ℝ
  C0 : 0 ≤ C
  ball : ∀ t ∉ H, ∀ v, low U ν v = v → ‖site t v‖^2 ≤ C * ‖v‖^2
  K : ℝ
  K0 : 0 ≤ K
  overlap : ∀ x, ∑ j, ‖χ j x‖^2 ≤ K * ‖x‖^2
  J : ℝ
  commute : ∀ x, ∑ j, ‖dirac U (χ j x) - χ j (dirac U x)‖^2 ≤ J * ‖x‖^2
  children : Site m → Finset (Site n)
  card : ∀ i ∈ Iᶜ, ((children i).card : ℝ) = b^4
  z : Fine n → Site m → Site n → Fibre
  E : Fine n → Site n × Fin 4 → ℝ
  E0 : ∀ x e, 0 ≤ E x e
  δ₀ : ℝ
  gradient : ∀ x, (∑ e, E x e) ≤
    28 * ‖dirac U x‖^2 + 120 * δ₀ * ‖x‖^2 + spatial S x
  cost : Site m → Site n → Site n → Site n × Fin 4 → ℝ
  A : ℝ
  A0 : 0 ≤ A
  δ : ℝ
  direct : ∀ x, ∀ i ∈ Iᶜ, ∀ y ∈ children i, ∀ a, p i a ≠ 0 →
    ‖T i a (site a.1 x) - z x i y‖^2 ≤
    (∑ e, cost i y a.1 e * E x e) + A * b^4 * δ^2 * ‖site a.1 x‖^2
  load : ∀ e, (∑ i ∈ Iᶜ, ∑ y ∈ children i, ∑ a, p i a * cost i y a.1 e) ≤ A*b^2
  threshold :
    let η := M + k * (2*C*K + (2/ν) * (2 * (J + K*μ)))
    η + A * (b^2 * (28*μ + 120*δ₀ + η) + b^4 * δ^2) ≤ ε

theorem actual_deficit (d : Data p T U b μ ε M r Z)
    (hH : hotTrace U μ d.H ≤ M) (x : Fine n) (hx : low U μ x = x) :
    b^4 * ∑ i, variance p T x i ≤ ε * ‖x‖^2 := by
  have hs := sparse_mass U x hx d.S d.H hH d.F d.k d.count d.χ (d.fix x)
    d.small d.C0 d.K0 d.ball d.overlap (d.commute x)
  have hA := d.A0
  have hR := edge_cost p T d.Iᶜ x b d.path_nonneg d.rows d.columns d.children d.card
    (d.z x) (d.E x) (d.E0 x) d.cost (show 0 ≤ d.A * b^4 * d.δ^2 by positivity)
    (d.direct x) d.load
  have he := low_energy U μ x
  rw [hx] at he
  refine variance_budget p T b d.path_nonneg d.columns d.I d.S d.cover x hs
    (G := ∑ e, d.E x e) (δ := d.δ) ?_ d.A0 ?_ d.threshold
  · exact hR.trans_eq (by ring)
  · linarith only [d.gradient x,he,hs]

theorem physical_estimate (d : Data p T U b μ ε M r Z)
    (W β mass : ℝ) (ha : gaugeDensity β U ≠ 0) (hm : 0 < mass)
    (hmμ : mass^2 ≤ μ) (hsmall : μ ≤ 1/2) (hr : 0 ≤ r) (hn : ∀ t, 0 ≤ Z t)
    (hb : 0 < b) (he : 0 < ε)
    (hZ : 4 * μ * r * ∑ i, marked U mass Z i ≤ M) :
    (∀ x, low U μ x = x →
      Real.exp W / b * ((1-ε) * ‖x‖^2) ≤ ‖measured p T b W x‖^2 ∧
      (1-ε) * ‖x‖^2 ≤ ‖normalized (measured p T b W) x‖^2) ∧
    (∀ v, normalized (measured p T b W) v = 0 →
      (1-ε)*μ * ‖v‖^2 ≤ ‖dirac U v‖^2) ∧
    (∀ q τ, τ ≤ (1-ε)*μ → HiddenGap U (measured p T b W) q τ) :=
  moving_bound p T U b W μ ε hb ((sq_nonneg _).trans hmμ) he d.path_nonneg d.rows
    d.columns (actual_deficit p T U b μ ε M r Z d
      ((tilt_trace U β mass μ r ha hm hmμ hsmall hr d.H Z hn d.strong).trans hZ))

#print axioms XuGap.MovingObserver.actual_deficit
#print axioms XuGap.MovingObserver.physical_estimate

end XuGap.MovingObserver

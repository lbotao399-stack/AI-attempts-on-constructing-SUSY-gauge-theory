import MarkedProduct.FreeScale

/-! The response in OA (14) is an equality in the limiting functional. No identity at finite cutoff is assumed for this test. -/

noncomputable section

open Filter Topology Set Function
open MeasureTheory
open LatticeDag LatticeDag.Flow
open scoped SchwartzMap
open GoT GoT.Theory LatticeGap LatticeDag.BoundsSplit LatticeDag.NameList
open LatticeDag.FieldNodes LatticeDag.Decay LatticeDag.Charges
open SparseRunning ChargedWave

namespace MarkedProduct

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {r : Rates} {a mesh I h : ℝ} {x : ℕ → ℂ}
  {e : V} {M T : ℕ → V →ₗ[ℂ] V} {v : ℕ → ℝ}
  {F : ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ}

def error (r : Rates) (a h mesh I : ℝ) (e : V)
    (F : ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (m : ℕ) : ℂ :=
  (mesh:ℂ)^4 * F m e e -
    (fraction a r.L (radius h m) (tier a h r.L m):ℂ)^2 * target I

def Identity (r : Rates) (a h : ℝ) (e : V) (T : ℕ → V →ₗ[ℂ] V)
    (F : ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x : ℕ → ℂ) (m : ℕ) : Prop :=
  let y := level a r.L (tier a h r.L m) T e
  (radius h m:ℂ)^2 * x m = F m y y

structure Fixed (r : Rates) (a h mesh I : ℝ) (e : V) (v : ℕ → ℝ)
    (M T : ℕ → V →ₗ[ℂ] V) (F : ℕ → V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (x : ℕ → ℂ) : Prop where
  act : ∀ j, (r.L:ℂ)^3 • M j e = (v j:ℂ) • e
  left : ∀ j, T j (M j e) = e
  price : ∀ q, first v q ∈ closure (PriceSet r q)
  same : ∀ᶠ m in atTop, Identity r a h e T F x m
  free : ∀ᶠ m in atTop, ‖error r a h mesh I e F m‖ ≤ tol r I

theorem selected (pa : 0 < a) (p : 0 < h) (ph : 0 < mesh) (pi : 0 < I)
    (t : Fixed r a h mesh I e v M T F x) :
    Selected r a h x ((1 - 1/2) * (2 * coeff a mesh I)) ((1 + 1/2) * (2 * coeff a mesh I)) := by
  filter_upwards [t.same,t.free,placement pa p r.step] with m y g z
  have k := mul_pos zero_lt_two (coeff_pos pa ph pi)
  refine ⟨_,t.price (tier a h r.L m),modulus_band k ?_⟩
  exact calibrated (r := r) (F := F m) pa ph pi (radius_pos h m) z
    (aligned_of_left (M := M) (T := T) (e := e) (fun j _ => t.act j) (fun j _ => t.left j)) y g

theorem relative_of_tendsto (p : 0 < I)
    (z : Tendsto (error r a h mesh I e F) atTop (𝓝 0)) :
    ∀ᶠ m in atTop, ‖error r a h mesh I e F m‖ ≤ tol r I := by
  filter_upwards [Metric.tendsto_nhds.mp z _ (tol_pos r p)] with m j
  rw [dist_zero_right] at j
  exact j.le

end MarkedProduct

#print axioms MarkedProduct.selected
#print axioms MarkedProduct.relative_of_tendsto

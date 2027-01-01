import ChargeLimit.NeumannScale

/-! The unnormalized weighted covariance inequality on a real cube. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def total (r : ℝ) (V : Space I → ℝ) := ∫ x in domain I r, density V x

def moment (r : ℝ) (V f : Space I → ℝ) := ∫ x in domain I r, density V x * f x

lemma fixed (hf : ∀ x ∈ closedBall 0 r, ContinuousAt f x) : Jet r (fun _ => f) f :=
  ⟨hf,fun x hx => (hf x hx).tendsto.comp (site x)⟩

lemma Potential.cont (hd : Potential r V) : ∀ x ∈ closedBall 0 r, ContinuousAt (density V) x :=
  fun _ hx => density_cont (hd _ hx).continuousAt

theorem Strong.unnormalized (hs : Strong r κ m V) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hk : 0 ≤ κ) (hd : Potential r V)
    (hf : Smooth r f) (hg : Smooth r g) :
    2*κ * |total r V * moment r V (f*g) - moment r V f * moment r V g| ≤
      total r V * (moment r V (cost m f) + moment r V (cost (fun i => (m i)⁻¹) g)) := by
  have ha := (fixed hd.cont).riemann hr
  have hb := (fixed fun x hx => ((hd.cont x hx).mul (hf x hx).continuousAt).mul
    (hg x hx).continuousAt).riemann hr
  have hc := (fixed fun x hx => (hd.cont x hx).mul (hf x hx).continuousAt).riemann hr
  have he := (fixed fun x hx => (hd.cont x hx).mul (hg x hx).continuousAt).riemann hr
  have hu := (budget_jet hd hf m).riemann hr
  have hv := (budget_jet hd hg (fun i => (m i)⁻¹)).riemann hr
  have ht := le_of_tendsto_of_tendsto
    (((ha.mul hb).sub (hc.mul he)).abs.const_mul (2*κ))
    (ha.mul (hu.add hv)) (hs.approximants hr hm hk hd f g)
  simpa only [total,moment,Pi.mul_apply,← mul_assoc] using ht

end ChargeLimit.Brascamp.Mesh

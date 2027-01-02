import TargetThinPolynomials.Fit
import TargetThinPolynomials.UniformLoad

/-! Uniform degree and growth of the original labels, with the actual fitting coefficients. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {F : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
open Filter Topology
variable {z : ℕ → ℝ}
def observed (z : ℕ → ℝ) (m : ℕ) (F : ℕ → ℕ → Bare →ₗ[ℂ] Bare) :=
  ∀ (v : Bare) (U : TargetReconstruction.Links) (g : Module.Dual ℂ Gluinos),
    slow z (fun n => g ((F m n v).1 U))

theorem label_rate (hz : Tendsto z atTop atTop) (aX : IsBare X F ι) (h : localSpan F)
    (hZ : ∀ l k, slow z (fun n => Z m n l k)) (hs : observed z m F) (v : X.R) :
    ∃ (q : ℕ) (b : ℕ → ℝ), slow z b ∧
      ∀ n (x : Lattice (K m n)), costs q (b n) (X.Φ m n v x) := by
  obtain ⟨u,w,rfl⟩ := aX.labels v
  obtain ⟨q,b,hb,hc⟩ := observed_cost hz (h w) (hs w)
  refine ⟨max 2 q,fun n => rowCost (Z m n) u + b n,
    (slow_row hz u hZ).add hb hz,fun n x => ?_⟩
  have e : X.Φ m n (ι w) x = fun U => bareField x U (F m n w) := by
    funext U
    exact aX.field _ _ _ _ _
  rw [map_add, Pi.add_apply, e]
  exact (target_cost X u x).add (hc n _ x)

theorem cost_rate {b : X.R → ℕ → ℝ} (hz : Tendsto z atTop atTop)
    (h : ∀ v, slow z (b v)) (w : Word X.R) :
    slow z (fun n => wordCost (fun v => b v n) w) := by
  induction w with
  | nil =>
    simp only [wordCost, List.map_nil, List.prod_nil]
    exact slow.const hz 1
  | cons e w ih =>
    simp only [wordCost, List.map_cons, List.prod_cons]
    exact (h e.1).mul ih

theorem word_nonneg {b : X.R → ℝ} (h : ∀ v, 0 ≤ b v) (w : Word X.R) :
    0 ≤ wordCost b w := by
  induction w with
  | nil => simp [wordCost]
  | cons e w ih =>
    rw [wordCost, List.map_cons, List.prod_cons]
    exact mul_nonneg (h _) ih

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.observed
#print axioms TargetThinPolynomials.label_rate
#print axioms TargetThinPolynomials.cost_rate
#print axioms TargetThinPolynomials.word_nonneg

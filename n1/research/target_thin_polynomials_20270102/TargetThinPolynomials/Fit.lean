import TargetThinPolynomials.Evaluation
import TargetThinPolynomials.FiniteGrowth

/-! Pointwise growth on actual infinite-lattice configurations pays for a single finite list of site monomials, uniform in the site and links. -/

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
theorem slow_row {Z : ℕ → Matrix Paper.Field Paper.Field ℂ}
    (hz : Tendsto z atTop atTop) (u : Paper.Field → ℂ)
    (h : ∀ l k, slow z (fun n => Z n l k)) :
    slow z (fun n => rowCost (Z n) u) := by
  refine slow.sum hz Finset.univ (fun k n => ‖∑ l, u l * Z n l k‖ * tariff k) ?_
  exact fun k => (slow.sum hz Finset.univ (fun l n => u l * Z n l k)
    (fun l => (slow.const hz (u l)).mul (h l k))).norm.mul (slow.const hz (tariff k))

theorem observed_cost (hz : Tendsto z atTop atTop)
    {f : ℕ → ℕ → Bare} (h : framed f)
    (hs : ∀ (U : TargetReconstruction.Links) (g : Module.Dual ℂ Gluinos),
      slow z (fun n => g ((f m n).1 U))) :
    ∃ (q : ℕ) (b : ℕ → ℝ), slow z b ∧
      ∀ n (k : ℕ+) (x : Lattice k), costs q (b n) (fun U => bareField x U (f m n)) := by
  obtain ⟨k,v,a,ha,he⟩ := on_frame hz h hs
  obtain ⟨q,b,_,hb⟩ := dictionary Finset.univ v
  refine ⟨q,fun n => ∑ i, ‖a n i‖ * b i,?_,fun n N x => ?_⟩
  · exact slow.sum hz Finset.univ (fun i n => ‖a n i‖ * b i)
      (fun i => (ha i).norm.mul (slow.const hz (b i)))
  · rw [← he n]
    exact hb (a n) N x

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.slow_row
#print axioms TargetThinPolynomials.observed_cost

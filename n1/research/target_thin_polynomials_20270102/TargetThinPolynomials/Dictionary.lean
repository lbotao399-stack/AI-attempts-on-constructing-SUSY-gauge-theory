import TargetThinPolynomials.Original
import TargetThinPolynomials.Combination

/-! A fixed dictionary of bare polynomials gives a degree and a coefficient cost at every site, without a bound on the mixing coefficients. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
def atBare (x : Lattice N) (U : GaugeField (N*2)) : Bare →ₗ[ℂ] Grassmann N where
  toFun v := bareField x U v
  map_add' v w := by simp [bareField]
  map_smul' z v := by simp [bareField]

theorem dictionary {ι : Type*} (s : Finset ι) (v : ι → Bare) :
    ∃ (q : ℕ) (b : ι → ℝ), (∀ i, 0 ≤ b i) ∧
      ∀ (a : ι → ℂ) (k : ℕ+) (x : Lattice k),
        costs q (∑ i ∈ s, ‖a i‖ * b i)
          (fun U => bareField x U (∑ i ∈ s, a i • v i)) := by
  choose d B hB h using fun i => fixed_bare (v i)
  refine ⟨s.sup d,B,hB,fun a k x => ?_⟩
  let A : ι → Observable k := fun i U => bareField x U (v i)
  have hk : (fun U => bareField x U (∑ i ∈ s, a i • v i)) =
      ∑ i ∈ s, a i • A i := by
    funext U
    change atBare x U _ = _
    rw [map_sum,Finset.sum_apply]
    simp only [map_smul,Pi.smul_apply]
    rfl
  rw [hk]
  exact costs.sum s _ _ fun i hi =>
    ((h i k x).scale (a i)).weaken (Finset.le_sup hi) le_rfl

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.atBare
#print axioms TargetThinPolynomials.dictionary

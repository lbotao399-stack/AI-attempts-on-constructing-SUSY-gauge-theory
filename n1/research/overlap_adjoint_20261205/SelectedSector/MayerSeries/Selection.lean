import MayerSeries.Truncation

/-! The same physical law admits arbitrary support classifications of the finite selections. Every internal series is still integrated on that law. -/
namespace XuGap.MayerSeries
noncomputable section
open scoped BigOperators

open Step17Source.Occupied.Marked ActualPhysicalWindowResidual851
open Matrix MeasureTheory Sprint19 ActualSelectedGramWindowBinding851
open ActiveLaw (active translate exponent squares Integrated)
open WindowLog (mean energy)
open scoped ENNReal
variable {G I R : Type} [Fintype G] [DecidableEq G] [Fintype R]
  (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) {g K : ℝ}
variable (a : Active W Y O g K) (hg : 0 < g)
  {h : (W.active → ℝ) → ℂ}
  (ht : MemLp h (4/3)
    (originalGaussianMeasure944 (active W.active (actualSymCovariance (fullSelectedGram W Y) O))⁻¹))

include a hg ht in
theorem grouping {B : Type} (key : Finset (RatioLabel G W.active) → B) :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    let F := fun t z => factor W Y O g t z * h z
    let f := fun z => Real.exp (exponent W Y C w g z) • h z
    let block := fun b z => ∑' t : ↑(key ⁻¹' {b}), F t z
    (∀ b, Integrable (block b) ν) ∧
      (∀ b, (∫ z, block b z ∂ν) = ∑' t : ↑(key ⁻¹' {b}), ∫ z, F t z ∂ν) ∧
      HasSum (fun b => ∫ z, block b z ∂ν) (∫ z, f z ∂ν) ∧
      Summable (fun b => ∫ z, ‖block b z‖ ∂ν) ∧
      (∑' b, ∫ z, ‖block b z‖ ∂ν) ≤ ∑' t, ∫ z, ‖F t z‖ ∂ν := by
  letI := countable (G:=G) (I:=W.active)
  have v := inserted W Y O a ht zero_le_one
  simp only [one_pow,one_mul] at v
  exact regroup v.1 v.2.1 (fun z => (affine W Y O a hg z).mul_right _) key

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.grouping

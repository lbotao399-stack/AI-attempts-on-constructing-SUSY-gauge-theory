import MayerSeries.Inserted

/-! The integral of the original exponential tilt is the unordered countable sum of the signed integrals. Integrability is a conclusion. -/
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

include a ht hg in
theorem expectation :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    let F := fun t z => factor W Y O g t z * h z
    let f := fun z => Real.exp (exponent W Y C w g z) • h z
    Summable (fun t => ∫ z, ‖F t z‖ ∂ν) ∧ Integrable f ν ∧
      HasSum (fun t => ∫ z, F t z ∂ν) (∫ z, f z ∂ν) := by
  letI := countable (G:=G) (I:=W.active)
  have v := inserted W Y O a ht zero_le_one
  simp only [one_pow,one_mul] at v
  refine ⟨v.2.1,exchange v.1 v.2.1 ?_⟩
  exact fun z => (affine W Y O a hg z).mul_right _

include a hg in
theorem denominator (i : Integrated W Y O) :
    let A := fullSelectedGram W Y
    let C := actualSymCovariance A O
    let w := mean A O (fullSelectedSource W Y)
    let ν := originalGaussianMeasure944 (active W.active C)⁻¹
    let d := ∫ z, Real.exp (exponent W Y C w g z) ∂ν
    0 < d ∧ d = Real.sqrt A⁻¹.det / Real.sqrt C.det *
      Real.exp (-energy W Y (ActiveLaw.minimizer W Y)/g^2) ∧
    Summable (fun t => ∫ z, ‖factor W Y O g t z‖ ∂ν) ∧
    HasSum (fun t => ∫ z, factor W Y O g t z ∂ν) (d : ℂ) := by
  obtain ⟨law,_,_,_,_,pos,eq,_⟩ := i.2.2 g hg
  letI := law.1
  have v := expectation W Y O a hg (memLp_const (1:ℂ))
  simp only [mul_one,Complex.real_smul,integral_complex_ofReal] at v
  exact ⟨pos,eq,v.1,v.2.2⟩

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.expectation
#print axioms XuGap.MayerSeries.denominator

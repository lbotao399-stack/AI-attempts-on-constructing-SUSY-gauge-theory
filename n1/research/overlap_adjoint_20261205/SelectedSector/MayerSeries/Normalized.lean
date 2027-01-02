import MayerSeries.Expectation

/-! The selected affine integral, its original denominator and the quotient of the two convergent series, with one real Gaussian argument. -/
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

def Normalized (W : Windows I G) (Y : Rows G R) (O : NativeWindowRoster G) (g : ℝ) : Prop :=
  let A := fullSelectedGram W Y
  let C := actualSymCovariance A O
  let w := mean A O (fullSelectedSource W Y)
  let ν := originalGaussianMeasure944 (active W.active C)⁻¹
  let d := ∑' t, ∫ z, factor W Y O g t z ∂ν
  let Z := ∫ x, Real.exp (-squares W Y x / g^2)
  0 < Z ∧ 0 < d.re ∧ d.im = 0 ∧
    d = ((Real.sqrt A⁻¹.det / Real.sqrt C.det *
      Real.exp (-energy W Y (ActiveLaw.minimizer W Y)/g^2) : ℝ) : ℂ) ∧
    Summable (fun t => ∫ z, ‖factor W Y O g t z‖ ∂ν) ∧
    ∀ f : (W.active → ℝ) → ℂ, StronglyMeasurable f →
      MemLp (fun z => f (translate W w g z)) (4/3) ν →
      let F := fun t z => factor W Y O g t z * f (translate W w g z)
      let b := fun x => Real.exp (-squares W Y x / g^2) • f x
      Integrable b ∧ Summable (fun t => ∫ z, ‖F t z‖ ∂ν) ∧
        Summable (fun t => ∫ z, F t z ∂ν) ∧
        Z⁻¹ • (∫ x, b x) = (∑' t, ∫ z, F t z ∂ν) / d

include a hg in
theorem normalized (i : Integrated W Y O) : Normalized W Y O g := by
  obtain ⟨pos,eq,s,d⟩ := denominator W Y O a hg i
  obtain ⟨_,_,z,_,_,_,_,obs⟩ := i.2.2 g hg
  unfold Normalized
  dsimp only
  rw [d.tsum_eq,Complex.ofReal_re,Complex.ofReal_im]
  refine ⟨z,pos,rfl,congrArg Complex.ofReal eq,s,?_⟩
  intro f hf ht
  obtain ⟨b,m,e⟩ := expectation W Y O a hg ht
  have v := obs f hf
  have j := v.1.mpr m
  refine ⟨j,b,e.summable,(v.2 j).2.trans ?_⟩
  rw [e.tsum_eq,Complex.real_smul,Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

end
end XuGap.MayerSeries
#print axioms XuGap.MayerSeries.Normalized
#print axioms XuGap.MayerSeries.normalized

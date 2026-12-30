import OriginalActualHeldInverseQuadraticScore432
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! True held-coordinate change (12.6): unheld Z unchanged, held
fixed U chart has Haar Jacobian ∏j(a_e)^-1, g^{-dim J} constant.
This adds its literal score to the SAME normalized marginal and
retains undivided density differentiation. -/
noncomputable section
open Matrix Filter Topology Set
open scoped BigOperators
namespace XuGap.OriginalActualHeldHaarScore432
open OriginalActualHeldInverseQuadraticScore432
variable {I H:Type*} [Fintype I] [DecidableEq I] [Fintype H]

def haarLog (j:H→ℝ→ℝ) (t:ℝ):ℝ:=-∑ h,Real.log (j h t)

def haarPrice (j:H→ℝ→ℝ) (j':H→ℝ) (t:ℝ):ℝ:=-∑ h,j' h/j h t

theorem haarLog_derivative {j:H→ℝ→ℝ} {j':H→ℝ} {x:ℝ}
    (hJ:∀ h,HasDerivAt (j h) (j' h) x) (hpos:∀ h,0<j h x):
    HasDerivAt (haarLog j) (haarPrice j j' x) x:=by
  have h:HasDerivAt (fun t=>∑ i:H,Real.log (j i t)) (∑ i:H,j' i/j i x) x:=
    HasDerivAt.fun_sum (fun i _=>(hJ i).log (hpos i).ne')
  exact h.neg

theorem actual_haar_exponential (j:H→ℝ→ℝ) (x:ℝ) (hpos:∀ h,0<j h x):
    Complex.exp (haarLog j x:ℂ)=∏ h:H,(j h x:ℂ)⁻¹:=by
  rw [haarLog,Complex.ofReal_neg,Complex.exp_neg,Complex.ofReal_sum,Complex.exp_sum]
  simp_rw [←Complex.ofReal_exp,Real.exp_log (hpos _)]
  rw [Finset.prod_inv_distrib]

def fullHeldDensity (κ a:ℂ) (C Q:ℝ→Matrix I I ℝ) (Z:ℝ→I→ℝ) (j:H→ℝ→ℝ) (t:ℝ):ℂ:=
  heldDensity κ a C Q Z t*Complex.exp (haarLog j t:ℂ)

theorem actual_full_held_score (κ a:ℂ) {C Q:ℝ→Matrix I I ℝ} {Z:ℝ→I→ℝ}
    {C' Q':Matrix I I ℝ} {Z':I→ℝ} {x:ℝ}
    (hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) x)
    (hQ:∀ i j,HasDerivAt (fun t=>Q t i j) (Q' i j) x)
    (hZ:∀ i,HasDerivAt (fun t=>Z t i) (Z' i) x)
    (hinv:∀ᶠ t in 𝓝 x,C t*Q t=1) (hcq:C x*Q x=1) (hqc:Q x*C x=1)
    (hdet:(C x).det≠0)
    {j:H→ℝ→ℝ} {j':H→ℝ} (hJ:∀ h,HasDerivAt (j h) (j' h) x) (hpos:∀ h,0<j h x):
    HasDerivAt (fullHeldDensity κ a C Q Z j)
      (fullHeldDensity κ a C Q Z j x*
        (heldScore a (Q x) C' (Z x) Z'+(haarPrice j j' x:ℂ))) x:=by
  have h:=actual_held_score κ a hC hQ hZ hinv hcq hqc hdet
  have hJ' := (haarLog_derivative hJ hpos).ofReal_comp.cexp
  have hh:=h.mul hJ'
  change HasDerivAt (fun t=>heldDensity κ a C Q Z t*Complex.exp (haarLog j t:ℂ))
    (heldDensity κ a C Q Z x*Complex.exp (haarLog j x:ℂ)*
      (heldScore a (Q x) C' (Z x) Z'+(haarPrice j j' x:ℂ))) x
  have he:heldDensity κ a C Q Z x*Complex.exp (haarLog j x:ℂ)*
      (heldScore a (Q x) C' (Z x) Z'+(haarPrice j j' x:ℂ))=
      (heldDensity κ a C Q Z x*heldScore a (Q x) C' (Z x) Z')*Complex.exp (haarLog j x:ℂ)+
      heldDensity κ a C Q Z x*(Complex.exp (haarLog j x:ℂ)*(haarPrice j j' x:ℂ)):=by ring
  rw [he]
  exact hh

end XuGap.OriginalActualHeldHaarScore432
#print axioms XuGap.OriginalActualHeldHaarScore432.haarLog_derivative
#print axioms XuGap.OriginalActualHeldHaarScore432.actual_haar_exponential
#print axioms XuGap.OriginalActualHeldHaarScore432.actual_full_held_score

import OriginalActualPhysicalWindowDefectJet432
import OriginalActualPhysicalWindowExponentialBind432
import Mathlib.Tactic
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualPhysicalWindowDefectExponential432
open ActualPhysicalWindowResidual851 OriginalActualPhysicalWindowJet432
 OriginalActualPhysicalWindowDefectJet432 OriginalActualPhysicalWindowExponentialBind432
variable {G:Type} [Fintype G] [DecidableEq G]

theorem actual_defect_jet_exp_entry (A:ℝ→Matrix G G ℝ) (D:Matrix G G ℝ)
    (O:NativeWindowRoster G) (u s:ℝ) (hu:0≤u)
    (hA:∀j k,HasDerivAt (fun t=>A t j k) (D j k) s)
    (hpos:∀ᶠt in 𝓝 s,(A t).PosDef)
    (d:G→G→ℝ) (τ:G→ℝ) (ρ R B K B' K' T S:ℝ)
    (hρ:0≤ρ)(hB:0≤B)(hK:0≤K)(hB':0≤B')(hK':0≤K')(hT:0≤T)(hS:0≤S)
    (hτ:∀x,0≤τ x)(hd:∀x y,0≤d x y)
    (htri:∀x y z,d x z≤d x y+d y z)
    (hmargin:∀i j,j∉O.patch i→R≤d j i)
    (hmove:∀x y,τ y≤τ x*T*Real.exp (ρ*d x y))
    (hBase:∀j k,|(A s+u•(1:Matrix G G ℝ)) j k|≤B*Real.exp (-4*ρ*d j k))
    (hDer:∀j k,|D j k|≤K*τ j*Real.exp (-4*ρ*d j k))
    (hInv:∀j k,|actualRtilde (A s) O u j k|≤B'*Real.exp (-4*ρ*d j k))
    (hInvDer:∀j k,|actualRtildeJet (A s) D O u j k|≤K'*τ j*Real.exp (-4*ρ*d j k))
    (hShell:∀x,∑y:G,Real.exp (-ρ*d x y)≤S) (j i:G):
    |actualDefectJet (A s) D O u j i|≤
      τ j*(K*B'+B*K'*T)*S*Real.exp (-ρ*R-ρ*d j i):=by
  have htj:=hτ j
  by_cases hj:j∈O.patch i
  · rw [actual_defect_inside_jet_zero A D O u s hu hA hpos i j hj,abs_zero]
    positivity
  · have hm:=hmargin i j hj
    let C:=τ j*(K*B'+B*K'*T)*Real.exp (-ρ*R-ρ*d j i)
    have hC:0≤C:=by dsimp [C]; positivity
    have hterm (k:G):
        |D j k*actualRtilde (A s) O u k i|+
          |(A s+u•(1:Matrix G G ℝ)) j k*actualRtildeJet (A s) D O u k i|≤
          C*Real.exp (-ρ*d j k):=by
      have htk:=hτ k
      have htri':=htri j k i
      have he1:Real.exp (-4*ρ*d j k)*Real.exp (-4*ρ*d k i)≤
          Real.exp (-ρ*R-ρ*d j i)*Real.exp (-ρ*d j k):=by
        rw [←Real.exp_add,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hm hρ,mul_le_mul_of_nonneg_left htri' hρ,
          mul_nonneg hρ (hd j k),mul_nonneg hρ (hd k i)]
      have he2:Real.exp (-4*ρ*d j k)*Real.exp (-4*ρ*d k i)*Real.exp (ρ*d j k)≤
          Real.exp (-ρ*R-ρ*d j i)*Real.exp (-ρ*d j k):=by
        rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hm hρ,mul_le_mul_of_nonneg_left htri' hρ,
          mul_nonneg hρ (hd j k),mul_nonneg hρ (hd k i)]
      have h1:|D j k| * |actualRtilde (A s) O u k i|≤
          τ j*(K*B')*(Real.exp (-ρ*R-ρ*d j i)*Real.exp (-ρ*d j k)):=by
        calc
          _≤(K*τ j*Real.exp (-4*ρ*d j k))*(B'*Real.exp (-4*ρ*d k i)):=
            mul_le_mul (hDer j k) (hInv k i) (abs_nonneg _) (by positivity)
          _=τ j*(K*B')*(Real.exp (-4*ρ*d j k)*Real.exp (-4*ρ*d k i)):=by ring
          _≤_:=mul_le_mul_of_nonneg_left he1 (by positivity)
      have h2:|(A s+u•(1:Matrix G G ℝ)) j k| * |actualRtildeJet (A s) D O u k i|≤
          τ j*(B*K'*T)*(Real.exp (-ρ*R-ρ*d j i)*Real.exp (-ρ*d j k)):=by
        calc
          _≤(B*Real.exp (-4*ρ*d j k))*(K'*τ k*Real.exp (-4*ρ*d k i)):=
            mul_le_mul (hBase j k) (hInvDer k i) (abs_nonneg _) (by positivity)
          _≤(B*Real.exp (-4*ρ*d j k))*(K'*(τ j*T*Real.exp (ρ*d j k))*Real.exp (-4*ρ*d k i)):=by
            gcongr
            exact hmove j k
          _=τ j*(B*K'*T)*(Real.exp (-4*ρ*d j k)*Real.exp (-4*ρ*d k i)*Real.exp (ρ*d j k)):=by ring
          _≤_:=mul_le_mul_of_nonneg_left he2 (by positivity)
      simp only [abs_mul]
      exact (add_le_add h1 h2).trans_eq (by dsimp [C];ring)
    unfold actualDefectJet
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply,←Finset.sum_add_distrib]
    calc
      _≤∑k:G,|D j k*actualRtilde (A s) O u k i+(A s+u•(1:Matrix G G ℝ)) j k*
              actualRtildeJet (A s) D O u k i|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑k:G,C*Real.exp (-ρ*d j k):=Finset.sum_le_sum fun k _=>
        (abs_add_le _ _).trans (hterm k)
      _≤C*S:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hShell j) hC
      _=_:=by dsimp [C];ring

end XuGap.OriginalActualPhysicalWindowDefectExponential432
#print axioms XuGap.OriginalActualPhysicalWindowDefectExponential432.actual_defect_jet_exp_entry

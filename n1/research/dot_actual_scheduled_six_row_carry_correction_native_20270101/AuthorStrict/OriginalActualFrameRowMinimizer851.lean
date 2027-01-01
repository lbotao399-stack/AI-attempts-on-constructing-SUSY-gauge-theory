import OriginalActualPredictorTrueMean851
import OriginalActualRepairPathCompatibility851
import Mathlib.Tactic

/-! Actual protected rooted-frame pair objective: the global minimizing
frame is an exact one-site mean minimizer after holding other endpoints.
The self pair is zero in the global objective; keeping its old endpoint
adds a nonnegative term, not a false independent self interaction. -/
namespace XuGap.ActualFrameRowMinimizer851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairPathCompatibility851
 ActualPredictorTrueMean851
open scoped BigOperators
noncomputable section

variable {I J:Type}[Fintype I][DecidableEq I][Fintype J]

def pairCost (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i j:I):ℝ:=
  ∑ o,w o*chord (h i*W i j o*(h j)⁻¹)^2

def totalCost (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2):ℝ:=∑ i,∑ j,pairCost W w h i j

def frozenRow (W:I→I→J→SU2)(w:J→ℝ)(h:I→SU2)(i:I)(q:SU2):ℝ:=
  ∑ j,∑ o,w o*chord (q*W i j o*(h j)⁻¹)^2

omit [Fintype I] [DecidableEq I] in theorem pairCostSymm (W:I→I→J→SU2)(w:J→ℝ)
    (rev:J≃J)(hW:∀i j o,W j i (rev o)=(W i j o)⁻¹)(hw:∀o,w (rev o)=w o)
    (h:I→SU2)(i j:I):pairCost W w h i j=pairCost W w h j i:=by
  unfold pairCost
  exact Fintype.sum_equiv rev _ _ (fun o=>by
    rw [hw,hW]
    have hh:h j*(W i j o)⁻¹*(h i)⁻¹=(h i*W i j o*(h j)⁻¹)⁻¹:=by group
    rw [hh,chordInv])

omit [Fintype I] [DecidableEq I] in theorem pairCostSelf (W:I→I→J→SU2)(w:J→ℝ)
    (hW:∀i o,W i i o=1)(h:I→SU2)(i:I):pairCost W w h i i=0:=by
  unfold pairCost
  have hc:chord (1:SU2)=0:=by rw [←ActualNativeQuaternionChord851.chordEuclidean,sub_self,norm_zero]
  simp [hW,hc]

theorem actualOneSiteDelta (D:I→I→ℝ)(i:I)
    (hsymm:∀a b,D a b=D b a)(hdiag:D i i=0)
    (hzero:∀a b,a≠i→b≠i→D a b=0):
    (∑ a,∑ b,D a b)=2*∑ b,D i b:=by
  have he:∀a b,D a b=(if a=i then D i b else 0)+(if b=i then D a i else 0):=by
    intro a b
    by_cases ha:a=i <;> by_cases hb:b=i <;> simp [ha,hb,hdiag,hzero] at *
  calc
    _=∑ a,∑ b,((if a=i then D i b else 0)+(if b=i then D a i else 0)):=by
      apply Finset.sum_congr rfl;intro a _
      apply Finset.sum_congr rfl;intro b _;exact he a b
    _=(∑ a,∑ b,if a=i then D i b else 0)+∑ a,∑ b,if b=i then D a i else 0:=by
      simp_rw [Finset.sum_add_distrib]
    _=(∑ b,D i b)+∑ a,D a i:=by
      rw [Finset.sum_comm (f:=fun a b=>if a=i then D i b else 0)]
      simp
    _=_:=by
      have h:(∑a,D a i)=∑ b,D i b:=Finset.sum_congr rfl (fun a _=>hsymm a i)
      rw [h];ring

theorem actualGlobalMinRow (W:I→I→J→SU2)(w:J→ℝ)
    (rev:J≃J)(hW:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hw:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)(hwp:∀o,0≤w o)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)
    (i:I)(q:SU2):frozenRow W w h i (h i)≤frozenRow W w h i q:=by
  let g:=Function.update h i q
  let D:=fun a b=>pairCost W w g a b-pairCost W w h a b
  have hs:∀a b,D a b=D b a:=by
    intro a b;unfold D
    rw [pairCostSymm W w rev hW hw g a b,pairCostSymm W w rev hW hw h a b]
  have hd:D i i=0:=by unfold D;rw [pairCostSelf W w hself g i,pairCostSelf W w hself h i,sub_self]
  have hz:∀a b,a≠i→b≠i→D a b=0:=by
    intro a b ha hb
    simp [D,pairCost,g,ha,hb]
  have htotal:0≤∑a,∑b,D a b:=by
    unfold D
    simp_rw [Finset.sum_sub_distrib]
    exact sub_nonneg.mpr (hmin g)
  rw [actualOneSiteDelta D i hs hd hz] at htotal
  have hrow:0≤∑ b,D i b:=by linarith
  have he:frozenRow W w h i q-frozenRow W w h i (h i)=
      (∑ b,D i b)+∑ o,w o*chord (q*(h i)⁻¹)^2:=by
    unfold frozenRow
    rw [←Finset.sum_sub_distrib]
    have hpoint:∀b,(∑ o,w o*chord (q*W i b o*(h b)⁻¹)^2)-
         (∑ o,w o*chord (h i*W i b o*(h b)⁻¹)^2)=
         D i b+(if b=i then (∑ o,w o*chord (q*(h i)⁻¹)^2) else 0):=by
      intro b
      by_cases hb:b=i
      · subst b
        rw [hd,if_pos rfl,zero_add]
        have hc:chord (1:SU2)=0:=by rw [←ActualNativeQuaternionChord851.chordEuclidean,sub_self,norm_zero]
        simp [hself,hc]
      · simp [D,pairCost,g,hb]
    rw [Finset.sum_congr rfl (fun b _=>hpoint b),Finset.sum_add_distrib]
    simp
  have hselfpos:0≤∑ o,w o*chord (q*(h i)⁻¹)^2:=Finset.sum_nonneg fun o _=>mul_nonneg (hwp o) (sq_nonneg _)
  linarith

end
end XuGap.ActualFrameRowMinimizer851
#print axioms XuGap.ActualFrameRowMinimizer851.pairCostSymm
#print axioms XuGap.ActualFrameRowMinimizer851.actualOneSiteDelta
#print axioms XuGap.ActualFrameRowMinimizer851.actualGlobalMinRow

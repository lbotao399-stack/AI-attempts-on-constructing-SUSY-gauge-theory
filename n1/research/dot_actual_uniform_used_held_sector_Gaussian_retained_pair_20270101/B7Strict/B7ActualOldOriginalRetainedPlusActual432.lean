import B7ActualOldOriginalConstObsCutRemoval432

/-! Exact original retained plusA/Auxiliary.plus observables, including
the actual A mean contact subtraction. This is a literal physical source
identification, not a replacement observer or a normalization assumption. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap LatticeGap.Xi GoT XuGap.ActualFiniteSU2OverlapU01 MeasureTheory
open B7ActualOldVacuumTwoCut
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def retainedPlus (a:ℝ)(w:Site n→ℂ)(c:ℂ):Obs n :=
  (∑x:Site n,w x • plusSite a x)-algebraMap ℂ _ c

def retainedCoverPlus (a:ℝ)(w:Site (2*n)→ℂ)(c:ℂ):Obs n :=
  (∑y:Site (2*n),w y • plusSite a (Magnetic.fold y))-algebraMap ℂ _ c

theorem retainedPlus_obsGauge (a:ℝ)(w:Site n→ℂ)(c:ℂ)(g:Site n→SU2):
    obsGauge g (retainedPlus a w c)=retainedPlus a w c:=by
  simp only [retainedPlus,map_sub,map_sum,map_smul,AlgHom.commutes,actual_plusSite_obsGauge]

theorem retainedCoverPlus_obsGauge (a:ℝ)(w:Site (2*n)→ℂ)(c:ℂ)(g:Site n→SU2):
    obsGauge g (retainedCoverPlus a w c)=retainedCoverPlus a w c:=by
  simp only [retainedCoverPlus,map_sub,map_sum,map_smul,AlgHom.commutes,actual_plusSite_obsGauge]

theorem actual_plusA_retained {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U:Config (P.tr.size i N)):
    plusA X i N f U=
      retainedPlus (P.tr.a N)
        (fun x=>(X.Z i N:ℂ)*(P.tr.a N^4:ℂ)*f (P.tr.pos i N x))
        (LatticeGap.expect (P.tr.β i N) (P.tr.m i N) (plusSmear X i N f)):=by
  simp only [plusA,plusSmear,retainedPlus,actual_A_plusRaw_site,Finset.smul_sum,smul_smul,mul_assoc]

theorem actual_plusP_retained {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U:Config (X.size N)):
    X.plus i N f U=
      retainedCoverPlus (P.tr.a N)
        (fun y=>(X.Z i N:ℂ)*(P.tr.a N^4:ℂ)*f (X.pos N y))
        (LatticeGap.expect (P.tr.β i N) 0 (plusSmear X i N f)):=by
  simp only [Auxiliary.plus,retainedCoverPlus,actual_P_plusRaw_site,Finset.smul_sum,smul_smul,mul_assoc]

theorem actual_plusA_constant {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U V:Config (P.tr.size i N)):plusA X i N f U=plusA X i N f V:=by
  rw [actual_plusA_retained,actual_plusA_retained]

theorem actual_plusP_constant {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U V:Config (X.size N)):X.plus i N f U=X.plus i N f V:=by
  rw [actual_plusP_retained,actual_plusP_retained]

theorem actual_plusA_obsGauge {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U:Config (P.tr.size i N))(g:Site (P.tr.size i N)→SU2):
    obsGauge g (plusA X i N f U)=plusA X i N f U:=by
  rw [actual_plusA_retained,retainedPlus_obsGauge]

theorem actual_plusP_obsGauge {P:Programme}(X:Auxiliary P)(i N:ℕ)(f:Test)
    (U:Config (X.size N))(g:Site (X.size N)→SU2):
    obsGauge g (X.plus i N f U)=X.plus i N f U:=by
  rw [actual_plusP_retained,retainedCoverPlus_obsGauge]

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_plusA_retained
#print axioms B7ActualOldOriginalObsGauge.actual_plusP_retained
#print axioms B7ActualOldOriginalObsGauge.actual_plusA_obsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_plusP_obsGauge

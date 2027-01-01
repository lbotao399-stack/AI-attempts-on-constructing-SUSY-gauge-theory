import ActualPortTargetWrappedPast432
/-! Genuine even/odd winding periodized raw local label at the physical
centered lattice positions. The two wrapped coefficients combine
only for a pure parity label; all fixed Z mixing retains actual
same scalar sign. No arbitrary source cut or unwrapped replacement. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat Matrix Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 900000
local instance : MeasurableSpace TargetMatrixSU2 := borel _
local instance : BorelSpace TargetMatrixSU2 := ⟨rfl⟩
variable {N:Side}[LinearOrder (Tx N (Fin 3))]

theorem actualPortTargetWrappedRawPast432(d:ℝ)(hd:0<d)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (l:ActualPortFieldLight432)(f:ActualPortSpace432→ℂ)
    (hf:∀x,f x≠0→-d/2<x 3 ∧ x 3<0):
    let F:=actualPortTargetRawSmear432 (N:=N) (d/N.val) Z l (actualPortTargetWrappedField432 d l f)
    (∀U,F U∈actualPortTargetPastGrass432 N) ∧
      (∀U V,(∀e,actualPortTargetPastLink432 (N:=N) e→U e=V e)→F U=F V) ∧
      (∀r:actualPortGrass432 (Tx N (Fin 3))→ₗ[ℂ]ℂ,Measurable (fun U=>r (F U)) ∧
        ∃C:ℝ,∀U,‖r (F U)‖≤C):=by
  let a:=d/(N.val:ℝ)
  have ha:0<a:=div_pos hd (by positivity)
  let g:=actualPortTargetWrappedField432 d l f
  let g':ActualPortSpace432→ℂ:=fun y=>if y 3<0 then g y else 0
  have hmask:∀y,g' y≠0→y 3<0:=by intro y hy; by_contra h; exact hy (by simp [g',h])
  have hsite:∀x:Site N,g (actualPortPositionPrefix432 a x)=g' (actualPortPositionPrefix432 a x):=by
    intro x
    by_cases hx:actualPortPositionPrefix432 a x 3<0
    · simp [g',hx]
    · have hcenter:=actualPortTargetWrappedCenteredSite432 (N:=N) d hd x
      have hz:g (actualPortPositionPrefix432 a x)=0:=by
        by_contra hn
        exact hx (actualPortTargetWrappedFieldPastSupport432 d hd l f hf
          (actualPortPositionPrefix432 a x) hcenter.1 hcenter.2 hn).2
      simp [g',hx,hz]
  have hEq:actualPortTargetRawSmear432 (N:=N) a Z l g=actualPortTargetRawSmear432 (N:=N) a Z l g':=by
    funext U
    unfold actualPortTargetRawSmear432
    exact Finset.sum_congr rfl fun x _=>by rw [hsite x]
  change (∀U,actualPortTargetRawSmear432 a Z l g U∈actualPortTargetPastGrass432 N)∧_
  rw [hEq]
  exact ⟨fun U=>actualPortTargetRawSmearPastMem432 a ha Z l g' hmask U,
    fun U V h=>actualPortTargetRawSmearPastLinks432 a ha Z l g' hmask U V h,
    fun r=>actualPortTargetRawSmearTame432 a Z l g' r⟩
theorem actualPortTargetWrappedRawFormula432(d:ℝ)
    (Z:Matrix ActualPortFieldLight432 ActualPortFieldLight432 ℂ)
    (l:ActualPortFieldLight432)(f:ActualPortSpace432→ℂ)(U:TargetNativeGaugeField (N*2)):
    let a:=d/(N.val:ℝ)
    actualPortTargetRawSmear432 a Z l (actualPortTargetWrappedField432 d l f) U=
      ∑x:Site N,(a:ℂ)^4 •
        (actualPortTargetWrapped432 d true f (actualPortPositionPrefix432 a x) •
          actualPortTargetWord432 U Z [(x,l)]+
         actualPortTargetWrapped432 d false f (actualPortPositionPrefix432 a x) •
          ((if actualPortFieldOdd432 l then (-1:ℂ) else 1) • actualPortTargetWord432 U Z [(x,l)])):=by
  intro a
  unfold actualPortTargetRawSmear432 actualPortTargetWrappedField432
  apply Finset.sum_congr rfl
  intro x hx
  simp only [smul_add,smul_smul,mul_add,add_smul]
  congr 2 <;> ring

end
end Paper
#print axioms Paper.actualPortTargetWrappedRawPast432

#print axioms Paper.actualPortTargetWrappedRawFormula432

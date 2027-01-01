import Step05ActualNativeHeldGaussianCenter432

/-! Original §12.1 extra hold profile, once per true distinct
physical held raw link. Its fixed post-L support radius Ct is
strictly below π/2 after the original coupling delay. The
center identity is global only AFTER the original profile
multiplier; no global exp/log inverse on the Gaussian carrier. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable {n:ℕ}[NeZero n]{I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link n×Fin 3))(A:Rows (Link n×Fin 3) RR)
    (y:ℝ)(Ubar UF:Config n)(frozen:Link n→Bool)(used:Finset I)
    (z:used→ℝ)(unused:I→ℝ)(held:Finset (Link n))

def actualNativeHeldLieRadius432(e:Link n):ℝ:=
  Real.sqrt (∑d:Fin 3,(actualHeldCoordinate w A (Real.sqrt y)⁻¹
    (actualHeldCompletion used z unused) (e,d))^2)

def actualNativeHeldProtectors432 (χ:Link n→ℝ→ℝ):ℝ:=
  ∏e∈held,χ e (actualNativeHeldLieRadius432 w A y used z unused e)

def actualNativeHeldCenteredCoordinate432(i:used):ℝ:=
  if (w.loc i.val).1∈held then
    Real.sqrt y*(actualOldSmallLog432
      (actualHeldNativeField w A (Real.sqrt y)⁻¹ Ubar UF frozen
      (actualHeldCompletion used z unused) (w.loc i.val).1*
      (Ubar (w.loc i.val).1)⁻¹) (w.loc i.val).2-w.mean A i.val)
  else z i

theorem actualNativeHeldLiveRadius432(χ:Link n→ℝ→ℝ)(a:ℝ)
    (hsmall:a<Real.pi/2)
    (hcut:∀e∈held,∀r,a<r→χ e r=0)
    (hlive:actualNativeHeldProtectors432 w A y used z unused held χ≠0)
    (e:Link n)(he:e∈held):
    actualNativeHeldLieRadius432 w A y used z unused e<Real.pi/2:=by
  have hne:χ e (actualNativeHeldLieRadius432 w A y used z unused e)≠0:=
    Finset.prod_ne_zero_iff.mp hlive e he
  have hle:actualNativeHeldLieRadius432 w A y used z unused e≤a:=
    le_of_not_gt (fun h=>hne (hcut e he _ h))
  exact lt_of_le_of_lt hle hsmall

theorem actualNativeHeldProtectedCenter432(χ:Link n→ℝ→ℝ)(a:ℝ)
    (hy:0<y)(hsmall:a<Real.pi/2)
    (hcut:∀e∈held,∀r,a<r→χ e r=0)
    (hfree:∀e∈held,frozen e=false)(i:used):
    actualNativeHeldProtectors432 w A y used z unused held χ*
      actualNativeHeldCenteredCoordinate432 w A y Ubar UF frozen used z unused held i=
    actualNativeHeldProtectors432 w A y used z unused held χ*z i:=by
  by_cases hlive:actualNativeHeldProtectors432 w A y used z unused held χ=0
  · simp [hlive]
  · have hrad:=actualNativeHeldLiveRadius432 w A y used z unused held χ a hsmall hcut hlive
    have hz:=actualNativeHeldGaussianCenter432 w A y Ubar UF frozen used z unused held hy hfree hrad
    rw [show actualNativeHeldCenteredCoordinate432 w A y Ubar UF frozen used z unused held i=z i
      from congrFun hz i]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeHeldLiveRadius432
#print axioms Step17Source.Occupied.Marked.actualNativeHeldProtectedCenter432


import ActualOldRawGroupedBallCardPrice432
import ActualOldGroupedRotorBlockDerivativeBounds432
import ActualOldNativeRotorSmooth432

/-! Actual original one stored rotor read implies a true nearby
physical source endpoint. This is the extra ROOT price needed
for E2's closed full trace over all original q, not merely a
uniform row bound at each q (which would lose volume). -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldReverseRawStep432(s:Step):Step:=(s.1,!s.2)

def actualOldReverseRawRoute432(p:List Step):List Step:=p.reverse.map actualOldReverseRawStep432

theorem actualOldRawMoveReverse432(x:Site n)(s:Step):
    move (move x s) (actualOldReverseRawStep432 s)=x:=by
  rcases s with ⟨i,b⟩
  cases b <;> simp [move,actualOldReverseRawStep432,retreat_advance,advance_retreat]

theorem actualOldRawReverseRouteEnd432(x:Site n)(p:List Step):
    actualOldRouteEnd432 (actualOldRouteEnd432 x p) (actualOldReverseRawRoute432 p)=x:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s ss ih=>
    rw [show actualOldReverseRawRoute432 (s::ss)=actualOldReverseRawRoute432 ss++
      [actualOldReverseRawStep432 s] by simp [actualOldReverseRawRoute432]]
    rw [actualOldRouteEnd432,actualOldRouteEndAppend432,ih]
    exact actualOldRawMoveReverse432 x s

theorem actualOldRawReach_symm432(x y:Site n)(R:ℕ)
    (h:actualOldRouteReach432 x y R):actualOldRouteReach432 y x R:=by
  obtain ⟨p,hp,he⟩:=h
  refine ⟨actualOldReverseRawRoute432 p,by simpa [actualOldReverseRawRoute432] using hp,?_⟩
  rw [←he,actualOldRawReverseRouteEnd432]

/-- A genuine stored-link read lies on the route at one of
its traversed actual endpoints. For a negative step it is
the actual positive predecessor, i.e. the arrival point. -/
theorem actualOldRawReadReach432(x:Site n)(p:List Step)(e:Link n)
    (he:e∈actualOldRouteRead x p):
    actualOldRouteReach432 x e.1 p.length:=by
  induction p generalizing x with
  | nil=>simp [actualOldRouteRead] at he
  | cons s ss ih=>
    simp only [actualOldRouteRead,List.mem_cons] at he
    rcases he with h|h
    · subst e
      rcases s with ⟨i,b⟩
      cases b
      · exact ⟨[(i,false)],by simp,by simp [actualOldRouteEnd432,actualOldStepRead,move]⟩
      · exact ⟨[],by simp,by simp [actualOldRouteEnd432,actualOldStepRead]⟩
    · obtain ⟨q,hq,hend⟩:=ih (move x s) h
      exact ⟨s::q,by simp;omega,by rw [actualOldRouteEnd432,hend]⟩

theorem actualOldAllRawReadSourceReach432(x:Site n)(R:ℕ)(e:Link n)
    (he:e∈actualOldAllRouteReads x R):
    x∈actualOldRawBall432 e.1 R:=by
  unfold actualOldAllRouteReads at he
  obtain ⟨r,hr,he⟩:=Finset.mem_biUnion.mp he
  obtain ⟨p,hp,he⟩:=Finset.mem_biUnion.mp he
  have hl:(List.ofFn p).length≤R:=by
    rw [List.length_ofFn]
    have hh:=Finset.mem_range.mp hr
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    actualOldRawReach_symm432 x e.1 R
      (actualOldRouteReachMono432 x e.1 hl (actualOldRawReadReach432 x (List.ofFn p) e
        (List.mem_toFinset.mp he)))⟩

/-- Actual single-rotor derivative block coefficient is zero
if the varied stored link is outside the entire true original
finite block read ball, even if source/target are nearby.
This is an equality of whole rotor functions, not an
accidental zero derivative on one chart. -/
theorem actualOldRawBlockRotorOutside432
    (A:Config n→Op n)(R:ℕ)(hA:ActualOldBlockRange432 A R)(U:Config n)
    (e:Link n)(a:Fin 3)(x y:Site n)(he:e∉actualOldAllRouteReads x R):
    (fun τ:ℝ=>actualOldSiteBlock (A ((colorRotation e a).flow.move τ U)) x y)=
      (fun _=>actualOldSiteBlock (A U) x y):=by
  funext τ
  apply hA.local
  intro l hl
  have hn:l≠e:=fun h=>he (h ▸ hl)
  simp [actualOldRotorStoredLink432,hn]

/-- Rooted positive block derivative indicator carries BOTH
the true endpoint reach and actual struck stored-link read.
It can be used in the true complete grouped strike price
with no synthetic volume sum. -/
def actualOldRootedDerivativeBlockPrice432(R:ℕ)(C:ℝ)(e:Link n)(x y:Site n):ℝ:=
  if e∈actualOldAllRouteReads x R then actualOldRawGroupedBallPrice432 R C x y else 0

theorem actualOldRootedDerivativeBlockPrice_total432(R:ℕ)(C:ℝ)(hC:0≤C)(e:Link n):
    (∑x:Site n,∑y:Site n,actualOldRootedDerivativeBlockPrice432 R C e x y)≤
      ((2*R+1:ℝ)^4)^2*C:=by
  classical
  have hrow:∀x:Site n,(∑y:Site n,actualOldRootedDerivativeBlockPrice432 R C e x y)≤
      if x∈actualOldRawBall432 e.1 R then (2*R+1:ℝ)^4*C else 0:=by
    intro x
    by_cases h:e∈actualOldAllRouteReads x R
    · simp [actualOldRootedDerivativeBlockPrice432,h,actualOldAllRawReadSourceReach432 x R e h]
      exact actualOldRawGroupedBallPrice_row432 R C hC x
    · by_cases hs:x∈actualOldRawBall432 e.1 R
      · simp [actualOldRootedDerivativeBlockPrice432,h,hs];positivity
      · simp [actualOldRootedDerivativeBlockPrice432,h,hs]
  refine (Finset.sum_le_sum fun x _=>hrow x).trans ?_
  have h:=actualOldRawGroupedBallPrice_row432 R ((2*R+1:ℝ)^4*C) (by positivity) e.1
  simpa [actualOldRawGroupedBallPrice432,mul_assoc,pow_two] using h

end
end XuGap.ActualMicroscopicRowsU01

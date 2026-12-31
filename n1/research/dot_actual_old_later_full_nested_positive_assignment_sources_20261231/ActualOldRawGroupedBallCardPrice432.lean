import ActualOldRawBlockRange432
import ActualOldNativeCenteredForestCore432

/-! True original native OLD route ball cardinality used for
the complete grouped T^k block row price. Every signed route
has four net lifted integers; chosen endpoint witness gives
an injection into the finite coordinate box even for wrapped
or short periods. No injectivity of the entire universal
box into the torus is required. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualReplicaParent851
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldRawSignedNet432 (p:List Step)(j:Fin 4):ℤ:=
  match p with
  | []=>0
  | s::ss=>(if s.1=j then if s.2 then 1 else -1 else 0)+
    actualOldRawSignedNet432 ss j

theorem actualOldRawSignedNet_bounds432 (p:List Step)(j:Fin 4):
    -(p.length:ℤ)≤actualOldRawSignedNet432 p j∧
      actualOldRawSignedNet432 p j≤(p.length:ℤ):=by
  induction p with
  | nil=>simp [actualOldRawSignedNet432]
  | cons s ss ih=>
    obtain ⟨h0,h1⟩:=ih
    rcases s with ⟨i,b⟩
    cases b <;> by_cases h:i=j <;> simp [actualOldRawSignedNet432,h] <;> omega

private theorem actualOldRawAdvanceRetreat432 (x:Site n)(i:Fin 4):
    advance (XuGap.ActualMicroscopicRowsU01.retreat x i) i=x:=by
  fin_cases i <;> simp [advance,XuGap.ActualMicroscopicRowsU01.retreat]

theorem actualOldRawCoordMove432 (x:Site n)(s:Step)(j:Fin 4):
    actualOldNativeCoord432 (move x s) j=
      actualOldNativeCoord432 x j+
        (if s.1=j then if s.2 then 1 else -1 else 0):=by
  rcases s with ⟨i,b⟩
  cases b
  · have h:=actualOldNativeCoordAdvance432 (XuGap.ActualMicroscopicRowsU01.retreat x i) i j
    rw [actualOldRawAdvanceRetreat432] at h
    by_cases e:i=j <;> simp [move,e] at h ⊢ <;> linear_combination -h
  · simpa [move] using actualOldNativeCoordAdvance432 x i j

theorem actualOldRawCoordRouteEnd432 (x:Site n)(p:List Step)(j:Fin 4):
    actualOldNativeCoord432 (actualOldRouteEnd432 x p) j=
      actualOldNativeCoord432 x j+(actualOldRawSignedNet432 p j:ZMod n):=by
  induction p generalizing x with
  | nil=>simp [actualOldRouteEnd432,actualOldRawSignedNet432]
  | cons s ss ih=>
    rw [actualOldRouteEnd432,ih,actualOldRawCoordMove432,actualOldRawSignedNet432]
    push_cast
    rcases s with ⟨i,b⟩
    cases b <;> by_cases h:i=j <;> simp [h] <;> ring

def actualOldRawBall432 (x:Site n)(R:ℕ):Finset (Site n):=
  Finset.univ.filter (fun y=>actualOldRouteReach432 x y R)

/-- Chosen signed route for each actual reachable endpoint,
not a draw and not a replacement of the original labelled
kernel. Only for cardinality of the positive support. -/
def actualOldRawBallPath432 (x:Site n)(R:ℕ)(y:↥(actualOldRawBall432 x R)):List Step:=
  Classical.choose (Finset.mem_filter.mp y.property).2

theorem actualOldRawBallPath_spec432(x:Site n)(R:ℕ)(y:↥(actualOldRawBall432 x R)):
    (actualOldRawBallPath432 x R y).length≤R∧
      actualOldRouteEnd432 x (actualOldRawBallPath432 x R y)=y.val:=
  Classical.choose_spec (Finset.mem_filter.mp y.property).2

def actualOldRawBallDigit432(x:Site n)(R:ℕ)(y:↥(actualOldRawBall432 x R))
    (j:Fin 4):Fin (2*R+1):=
  let z:=actualOldRawSignedNet432 (actualOldRawBallPath432 x R y) j+(R:ℤ)
  ⟨z.toNat,by
    have h:=actualOldRawSignedNet_bounds432 (actualOldRawBallPath432 x R y) j
    have hl:((actualOldRawBallPath432 x R y).length:ℤ)≤(R:ℤ):=
      Int.ofNat_le.mpr (actualOldRawBallPath_spec432 x R y).1
    omega⟩

theorem actualOldRawBallDigit_injective432(x:Site n)(R:ℕ):
    Function.Injective (actualOldRawBallDigit432 x R):=by
  intro y z h
  apply Subtype.ext
  apply siteCoordInjective
  intro j
  change actualOldNativeCoord432 y.val j=actualOldNativeCoord432 z.val j
  rw [←(actualOldRawBallPath_spec432 x R y).2,←(actualOldRawBallPath_spec432 x R z).2,
    actualOldRawCoordRouteEnd432,actualOldRawCoordRouteEnd432]
  have hD:=congrArg (fun i:Fin (2*R+1)=>i.val) (congrFun h j)
  unfold actualOldRawBallDigit432 at hD
  have hy:=actualOldRawSignedNet_bounds432 (actualOldRawBallPath432 x R y) j
  have hz:=actualOldRawSignedNet_bounds432 (actualOldRawBallPath432 x R z) j
  have hyl:((actualOldRawBallPath432 x R y).length:ℤ)≤(R:ℤ):=
    Int.ofNat_le.mpr (actualOldRawBallPath_spec432 x R y).1
  have hzl:((actualOldRawBallPath432 x R z).length:ℤ)≤(R:ℤ):=
    Int.ofNat_le.mpr (actualOldRawBallPath_spec432 x R z).1
  have he:actualOldRawSignedNet432 (actualOldRawBallPath432 x R y) j=
      actualOldRawSignedNet432 (actualOldRawBallPath432 x R z) j:=by omega
  rw [he]

theorem actualOldRawBallCard432 (x:Site n)(R:ℕ):
    (actualOldRawBall432 x R).card≤(2*R+1)^4:=by
  classical
  simpa using Fintype.card_le_of_injective (actualOldRawBallDigit432 x R)
    (actualOldRawBallDigit_injective432 x R)

/-- Original full complete T^k cutoff group support positive
row price (one scalar block price per true physical reachable
pair, not one per spin/color subpath). A genuine norm cap C
on the cutoff block provides the actual coefficient bound. -/
def actualOldRawGroupedBallPrice432 (R:ℕ)(C:ℝ)(x y:Site n):ℝ:=
  if y∈actualOldRawBall432 x R then C else 0

theorem actualOldRawGroupedBallPrice_row432(R:ℕ)(C:ℝ)(hC:0≤C)(x:Site n):
    (∑y:Site n,actualOldRawGroupedBallPrice432 R C x y)≤(2*R+1:ℝ)^4*C:=by
  classical
  unfold actualOldRawGroupedBallPrice432
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast actualOldRawBallCard432 x R) hC

end
end XuGap.ActualMicroscopicRowsU01

import ActualOldNativeParentPathLipschitzRebound432
import Step05ActualNativeSignedPathEnergyGeneric432

/-! Actual original signed physical path read is zero if all
stored links in its true parent ball vanish. Negative occurrences
read the actual retreat predecessor. No artificial support. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n m:ℕ}[NeZero n][NeZero m]
local instance pathSupportMetric:PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m

theorem rawTopNativeSignedPathSupport432(L:ℕ)(hn:n=L*m)(z:NativeSite m)
    (R:ℝ)(v:Link n→ℝ)
    (hv:∀e:Link n,dist z (nativeCenteredParent (m:=m) L e.1)≤R→v e=0)
    (x:Site n)(p:List Step)
    (hx:dist z (nativeCenteredParent (m:=m) L x)+(p.length:ℝ)≤R):
    sumSigned v x p=0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    have hlen:(↑(s::p).length:ℝ)=(p.length:ℝ)+1:=by simp
    rw [hlen] at hx
    have hlen0:0≤(p.length:ℝ):=by positivity
    have hstep:dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (stepEnd x s))≤1:=
      actualOldNativeParentStepDist432 L hn x s
    have hdist:dist z (nativeCenteredParent (m:=m) L (stepEnd x s))≤
        dist z (nativeCenteredParent (m:=m) L x)+1:=
      calc
        _≤dist z (nativeCenteredParent (m:=m) L x)+dist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (stepEnd x s)):=
          dist_triangle z (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L (stepEnd x s))
        _≤_:=by linarith
    have hp:=ih (stepEnd x s) (by linarith)
    simp only [sumSigned,hp,add_zero]
    cases s with
    | inl j=>
      unfold stepVal
      exact hv (x,j) (by linarith)
    | inr j=>
      unfold stepVal
      have h:dist z (nativeCenteredParent (m:=m) L (retreat x j))≤R:=by
        change dist z (nativeCenteredParent (m:=m) L (stepEnd x (.inr j)))≤R
        exact le_trans hdist (by linarith)
      change -v (retreat x j,j)=0
      rw [hv (retreat x j,j) h,neg_zero]

theorem rawTopNativeSignedPathAbs432(v:Link n→ℝ)(A:ℝ)(hA:0≤A)(hv:∀e,|v e|≤A)
    (x:Site n)(p:List Step):|sumSigned v x p|≤(p.length:ℝ)*A:=by
  induction p generalizing x with
  | nil=>simp [sumSigned]
  | cons s p ih=>
    have hs:|stepVal v x s|≤A:=by
      cases s with
      | inl j=>exact hv (x,j)
      | inr j=>simpa [stepVal] using hv (retreat x j,j)
    rw [show sumSigned v x (s::p)=stepVal v x s+sumSigned v (stepEnd x s) p from rfl]
    refine (abs_add_le _ _).trans ((add_le_add hs (ih _)).trans_eq ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPathSupport432

#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedPathAbs432

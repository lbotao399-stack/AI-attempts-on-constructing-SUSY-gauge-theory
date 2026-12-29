import XuGap.ActualStationaryNativePhysicalPath948

/-! The original physical SU2 path itself, prior to taking Ad.
The retained forward query fixes the actual fundamental link including
the central sign; equality of its adjoint image alone is insufficient. -/
namespace XuGap.ActualStationaryFundamentalPath944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config SU2)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryNativePhysicalPath948
open XuGap.ActualStationaryPathQueryRead948
noncomputable section
variable {n:ℕ} [NeZero n]

def fundamentalStep (A:Config n) (x:FlatSite n) (s:Step):SU2:=
  carry A ((neutralSite n).symm x) (turnStep s)

theorem fundamental_query_eq (A B:Config n) (x:FlatSite n) (s:Step)
    (h:A (forwardQuery x s)=B (forwardQuery x s)):
    fundamentalStep A x s=fundamentalStep B x s:=by
  unfold fundamentalStep carry
  by_cases hs:(turnStep s).2=true
  · simp only [hs,if_true]
    simpa only [forwardQuery,hs,if_true] using h
  · have hf:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [hf,Bool.false_eq_true,if_false]
    have hh:A (retreat ((neutralSite n).symm x) (turnStep s).1,(turnStep s).1)=
      B (retreat ((neutralSite n).symm x) (turnStep s).1,(turnStep s).1):=by
      simpa only [forwardQuery,hf,Bool.false_eq_true,if_false] using h
    exact congrArg Inv.inv hh

def fundamentalPath (A:Config n) (x:FlatSite n) (l:List Step):SU2:=
  pathProduct (fun x s=>torusShift n x (stepVector s)) (fundamentalStep A) x l

theorem fundamental_path_query_eq (A B:Config n) (x:FlatSite n) (l:List Step)
    (h:∀ q∈pathQueries x l,A q=B q):
    fundamentalPath A x l=fundamentalPath B x l:=by
  exact path_product_eq (fun x s=>torusShift n x (stepVector s)) forwardQuery A B
    (fundamentalStep A) (fundamentalStep B) (fundamental_query_eq A B) x l h

end
end XuGap.ActualStationaryFundamentalPath944
#print axioms XuGap.ActualStationaryFundamentalPath944.fundamental_query_eq
#print axioms XuGap.ActualStationaryFundamentalPath944.fundamental_path_query_eq

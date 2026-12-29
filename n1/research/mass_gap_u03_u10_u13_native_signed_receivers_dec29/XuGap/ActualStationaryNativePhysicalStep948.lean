import NativeStep

/-! Original fundamental forward-link query for a reflected native signed step. -/
noncomputable section
namespace XuGap.ActualStationaryNativePhysicalStep948
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
variable {n:ℕ} [NeZero n]
abbrev Query (n:ℕ):Type:=Site n×Fin 4

def forwardQuery (x:FlatSite n) (s:Step):Query n:=
  let y:=(neutralSite n).symm x
  let t:=turnStep s
  (if t.2 then y else retreat y t.1,t.1)

theorem native_query_eq (A B:Config n) (x:FlatSite n) (s:Step)
    (h:A (forwardQuery x s)=B (forwardQuery x s)):
    nativeU A x s=nativeU B x s:=by
  apply congrArg adMatrix
  unfold carry
  by_cases hs:(turnStep s).2=true
  · simp only [hs,if_true]
    simpa only [forwardQuery,hs,if_true] using h
  · have hfalse:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [hfalse,Bool.false_eq_true,if_false]
    have hh:A (retreat ((neutralSite n).symm x) (turnStep s).1,(turnStep s).1)=
      B (retreat ((neutralSite n).symm x) (turnStep s).1,(turnStep s).1):=by
      simpa only [forwardQuery,hfalse,Bool.false_eq_true,if_false] using h
    exact congrArg Inv.inv hh

end XuGap.ActualStationaryNativePhysicalStep948
end
#print axioms XuGap.ActualStationaryNativePhysicalStep948.native_query_eq

import ActualOldNativeFirstMIDFlatTangent432
import Step05ActualNativeFirstLiftedAffineMean432

/-! Actual first hard two MID physical raw field tangent in one fixed
color matrix. The two stored raw affine reads use the actual native
hard-center site and its actual positive successor. No periodic global
affine potential or independently fitted soft tangent. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSU2HaarU01 (mat)
open scoped BigOperators Matrix
noncomputable section
variable (N:ℕ+)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

theorem actualAffineHardMIDDerivative432(L:ℕ)(hL:0<L)
    (V:ℝ→Paper.GaugeField (N*2))(A:Link (N*2).val→Matrix (Fin 2) (Fin 2) ℂ)
    (e:Link N.val)(i j:Fin 2)(b:Fin 4→Fin 4→ℝ)(hdiag:∀i,b i i=0)
    (y:FirstLiftedCoord432)(K:Matrix (Fin 2) (Fin 2) ℂ)
    (h0:∀l,sourceConfig (N*2) cutF (V 0) l=1)
    (hA:∀l a b,HasDerivAt (fun t:ℝ=>mat (sourceConfig (N*2) cutF (V t) l) a b) (A l a b) 0)
    (hRead0:A ((siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1)),e.2)=
      firstLiftedAffine432 b (1/(2*(L:ℝ))^2) (fun j=>2*y j) e.2 • K)
    (hRead1:A (advance ((siteEquiv (N*2) cutF).symm (Paper.fineSite (siteEquiv N cutN e.1))) e.2,e.2)=
      firstLiftedAffine432 b (1/(2*(L:ℝ))^2) (fun j=>2*y j+firstLiftedAxis432 e.2 j) e.2 • K):
    HasDerivAt (fun t:ℝ=>mat (actualFirstRawMIDConfig432 N cutN (V t) e) i j)
      ((firstLiftedAffine432 b (1/(L:ℝ)^2) y e.2 • K) i j) 0:=by
  have hd:=actualFirstMIDFlatTangentRead432 N cutF cutN V A e i j h0 hA
  unfold actualFirstMIDFlatTangent432 at hd
  rw [hRead0,hRead1,←add_smul,actualFirstHardTwoAffineLift432 b hdiag L hL y e.2] at hd
  exact hd
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualAffineHardMIDDerivative432

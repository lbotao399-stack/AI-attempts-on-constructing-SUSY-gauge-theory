import XuGap.NativeDonorColorReality947
namespace XuGap.NativeDonorColorEntries947
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualNativeColorNorm XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.NativeDonorColorBridge947 XuGap.NativeDonorColorReality947

def donorEntries (u:U):Matrix (Fin 3) (Fin 3) ℂ:=fun i j=>donorAd u (donorBasis j) i

theorem donorBasis_expand (v:Color):(∑ j:Fin 3,v j • donorBasis j)=v:=by
  apply PiLp.ext
  intro i
  change (EuclideanSpace.proj i) (∑ j:Fin 3,v j • donorBasis j)=v i
  rw [map_sum]
  simp [donorBasis,EuclideanSpace.single_apply]

theorem donorEntries_action (u:U):colorOp (donorEntries u)=donorAd u:=by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro i
  rw [colorOp_apply]
  conv_rhs => rw [← donorBasis_expand v]
  rw [map_sum]
  simp only [map_smul]
  change (∑ j:Fin 3,donorAd u (donorBasis j) i*v j)=
    (EuclideanSpace.proj i) (∑ j:Fin 3,v j • donorAd u (donorBasis j))
  rw [map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem donorEntries_real (u:U) (hu:SU u) (i j:Fin 3):
  star (donorEntries u i j)=donorEntries u i j:=donorAd_entry_real u hu i j

theorem donorEntries_mul (u v:U):donorEntries (u*v)=donorEntries u*donorEntries v:=by
  ext i j
  change donorAd (u*v) (donorBasis j) i=(donorEntries u*donorEntries v) i j
  rw [donorAd_mul]
  change donorAd u (donorAd v (donorBasis j)) i=_
  rw [←donorEntries_action u,colorOp_apply,Matrix.mul_apply]
  rfl

end
end XuGap.NativeDonorColorEntries947
#print axioms XuGap.NativeDonorColorEntries947.donorBasis_expand
#print axioms XuGap.NativeDonorColorEntries947.donorEntries_action
#print axioms XuGap.NativeDonorColorEntries947.donorEntries_real
#print axioms XuGap.NativeDonorColorEntries947.donorEntries_mul

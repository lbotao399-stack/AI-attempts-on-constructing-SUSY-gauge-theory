import XuGap.ActualStationaryRootGauge948
import XuGap.NativeStationaryGaugeLeading947

/-! One common gauge replacement for the entire original homogeneous
leading graph coefficient. No term-dependent gauge change. -/
noncomputable section
namespace XuGap.ActualStationaryRootGaugeLeading948
open XuGap.NativePTransitions947 XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryPathForceJets948 XuGap.ActualStationaryRootGauge948
open XuGap.NativeStationaryGaugeLeading947
variable {F:Type*} [AddCommGroup F] [Module ℝ F]

def gradient (ξ:Site→Mat):LinkLog :=
  fun x i=>ξ (x+stepVector (i,true))-ξ x

def rootedField (A:LinkLog) (root:Site) (P:Site→List Step):LinkLog :=
  A-gradient (gaugeParameter A root P)

theorem linear_whole_row (K:LinkLog→ₗ[ℝ]F)
    (hK:∀ A:LinkLog,∀ ξ:Site→Mat,K (A+gradient ξ)=K A)
    (A:LinkLog) (root:Site) (P:Site→List Step) : K (rootedField A root P)=K A := by
  unfold rootedField
  rw [map_sub,linear_gradient_zero K (gradient (gaugeParameter A root P)) (fun v=>hK v _),sub_zero]

theorem bilinear_whole_row (K:LinkLog→ₗ[ℝ] LinkLog→ₗ[ℝ]F)
    (hs:∀ A B,K A B=K B A)
    (hK:∀ A:LinkLog,∀ ξ:Site→Mat,K (A+gradient ξ) (A+gradient ξ)=K A A)
    (A B:LinkLog) (root:Site) (P:Site→List Step) :
    K (rootedField A root P) (rootedField B root P)=K A B := by
  have hξ (ξ:Site→Mat):=(bilinear_gradient_zero K hs (gradient ξ) (fun v=>hK v ξ))
  unfold rootedField
  simp only [map_sub,LinearMap.sub_apply]
  rw [(hξ (gaugeParameter B root P)).1 A,(hξ (gaugeParameter A root P)).2 B,
      (hξ (gaugeParameter B root P)).1 (gradient (gaugeParameter A root P))]
  abel

theorem actual_positive_read (A:LinkLog) (root:Site) (P:Site→List Step)
    (hP:∀ x,root+displacement stepVector (P x)=x) (x:Site) (i:Fin 4) :
    rootedField A root P x i=(actualLogs A root (loopRoute P x (i,true))).sum := by
  rw [rooted_gauge_read A root P hP x (i,true)]
  simp [rootedField,gradient,signedLog]
  abel

end XuGap.ActualStationaryRootGaugeLeading948
end
#print axioms XuGap.ActualStationaryRootGaugeLeading948.linear_whole_row
#print axioms XuGap.ActualStationaryRootGaugeLeading948.bilinear_whole_row
#print axioms XuGap.ActualStationaryRootGaugeLeading948.actual_positive_read

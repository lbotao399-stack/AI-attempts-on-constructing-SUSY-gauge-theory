import XuGap.ActualStationaryReflectedPair948

/-! Same original physical and native quaternionic reality under
the actual reflected anti-linear pair. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPairReality948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualStationaryReflectedJet948 XuGap.ActualStationaryReflectedPair948
variable {n:ℕ} [NeZero n]
local notation "NMat" => Matrix (FullIndex n) (FullIndex n) ℂ

theorem left_read (A:NMat) (i j:Slot n):
    ((pullMatrix A * pairPhysical (n:=n)):Op n) i j =
      spinPhase i.2.1 * (A*jMatrix n) (nativeSlot n i) (nativeSlot n j) * spinPhase j.2.1 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,←Equiv.sum_comp (nativeSlot n)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pairPhysical_entry]
  unfold pullMatrix
  simp only [mul_assoc,←mul_assoc (star (spinPhase k.2.1)) (spinPhase k.2.1),phase_star,one_mul]

theorem right_read (A:NMat) (i j:Slot n):
    ((pairPhysical (n:=n) * (pullMatrix A).map star):Op n) i j =
      spinPhase i.2.1 * (jMatrix n*A.map star) (nativeSlot n i) (nativeSlot n j) * spinPhase j.2.1 := by
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul,←Equiv.sum_comp (nativeSlot n)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pairPhysical_entry]
  unfold pullMatrix
  simp only [Matrix.map_apply,StarMul.star_mul,star_star]
  calc
    _ = spinPhase i.2.1 * jMatrix n (nativeSlot n i) (nativeSlot n k) *
          (spinPhase k.2.1*star (spinPhase k.2.1)) * star (A (nativeSlot n k) (nativeSlot n j)) *
          spinPhase j.2.1 := by ring
    _ = _ := by rw [mul_comm (spinPhase k.2.1) (star (spinPhase k.2.1)),phase_star,mul_one]; ring

theorem reflected_real (G:Op n) (h:jReal pairPhysical G):
    jReal (jMatrix n) (pushMatrix G) := by
  ext a b
  obtain ⟨i,rfl⟩:∃ i:Slot n,nativeSlot n i=a:=(nativeSlot n).surjective a
  obtain ⟨j,rfl⟩:∃ j:Slot n,nativeSlot n j=b:=(nativeSlot n).surjective b
  have hh:=congrArg (fun A:Op n=>A i j) h
  change ((G*pairPhysical (n:=n)):Op n) i j=((pairPhysical (n:=n)*G.map star):Op n) i j at hh
  rw [←pull_push G,left_read,right_read] at hh
  have hi:spinPhase i.2.1≠0:=norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  have hj:spinPhase j.2.1≠0:=norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  exact mul_left_cancel₀ hi (mul_right_cancel₀ hj hh)

end XuGap.ActualStationaryReflectedPairReality948
end
#print axioms XuGap.ActualStationaryReflectedPairReality948.left_read
#print axioms XuGap.ActualStationaryReflectedPairReality948.right_read
#print axioms XuGap.ActualStationaryReflectedPairReality948.reflected_real

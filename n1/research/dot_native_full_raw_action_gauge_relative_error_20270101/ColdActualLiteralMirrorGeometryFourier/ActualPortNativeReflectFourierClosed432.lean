import ActualPortNativeFourierReflectGeneric432
/-! Exact finite Fourier reflection coefficient in matrix product
form, resolving both cut branches. This is a purely algebraic
reduction, before physical pairing, AP seam and parity rebind. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped Classical BigOperators Matrix
noncomputable section
set_option maxHeartbeats 500000
variable {n:Type*}[Fintype n][LinearOrder n]

theorem actualPortNativeReflectFourierClosed432(s:Finset n)(J:Op n)(P:UNI n)
    (hSupport:∀i j,j∉s→J i j=0)(hLeft:∀i j,i∉s→J i j=0)
    (hFlip:∀i j,(i∈s ↔ j∈s)→P.val j i=0)(i k:n):
    actualPortNativeReflectFourierCoeff432 s J P i k=
      if i∈s then -Complex.I*(∑j,star (J i j)*P.val k j)
      else -Complex.I*(∑l,star (P.val l i)*J l k):=by
  unfold actualPortNativeReflectFourierCoeff432
  by_cases hi:i∈s
  · rw [if_pos hi]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjs:j∈s
    · have hzero:∀ l∈s,P.val l j=0:=fun l hl=>hFlip j l (by simp [hjs,hl])
      by_cases hk:k∈s
      · rw [hzero k hk,mul_zero,mul_zero]
        apply Finset.sum_eq_zero
        intro l hl
        by_cases hls:l∈s
        · simp [actualPortNativeReflectBareCoeff432,hjs,hzero l hls]
        · have hlk:l≠k:=fun e=>hls (e.symm ▸ hk)
          simp [actualPortNativeBareFourierCoeff432,hls,hlk]
      · rw [Finset.sum_eq_single k]
        · simp [actualPortNativeFourierBareCoeff432,actualPortNativeReflectBareCoeff432,
            actualPortNativeBareFourierCoeff432,hi,hjs,hk]
          ring
        · intro l hl hlk
          by_cases hs:l∈s
          · simp [actualPortNativeReflectBareCoeff432,hjs,hzero l hs]
          · simp [actualPortNativeBareFourierCoeff432,hs,hlk]
        · simp
    · simp [actualPortNativeFourierBareCoeff432,hi,hSupport i j hjs]
  · rw [if_neg hi,Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      by_cases hs:l∈s
      · simp [actualPortNativeFourierBareCoeff432,actualPortNativeReflectBareCoeff432,
          actualPortNativeBareFourierCoeff432,hi,hs]
        ring
      · simp [actualPortNativeFourierBareCoeff432,actualPortNativeReflectBareCoeff432,hi,
          hFlip i l (by simp [hi,hs]),hLeft l k hs]
    · intro j hj hji
      simp [actualPortNativeFourierBareCoeff432,hi,Ne.symm hji]
    · simp
end
end Paper
#print axioms Paper.actualPortNativeReflectFourierClosed432

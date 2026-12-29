import XuGap.ActualStationaryNativeProjectorJets948
import XuGap.ActualStationaryNativeProjectorSource948

/-! Register the finite Taylor packet at the identical native flat
physical field. Its base occupied projector is not merely a
formal algebraic P0; it is actual occupiedNative on A0. -/
noncomputable section
namespace XuGap.ActualStationaryNativeProjectorRegister948
open scoped Matrix BigOperators
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualMagneticWeightedSign
open XuGap.ActualStationaryNativeProjectorSource948
open XuGap.ActualStationaryNativeProjectorJets948
variable {n:ℕ} [NeZero n]

theorem actual_native_flat_projector (k:ℕ) (A:Config n) (h:loops A 0):
    occupiedNative k A=(1/2:ℂ)•(1-signSource k A) := by
  have hB:=native_flat_defect k A h
  have he:(weightedSignTail (0:Matrix (FullIndex n) (FullIndex n) ℂ))=0:=by
    ext i j
    unfold weightedSignTail
    simp
  have hzero:loss (0:ℝ)<1:=by norm_num [loss]
  rw [native_occupied_exact_series k A 0 (by norm_num) h hzero,hB,sub_self,he,add_zero,mul_one]
  module

theorem actual_native_packet_base (k:ℕ) (A:Config n) (h:loops A 0)
    (B:J (I:=FullIndex n)) (hB:B.c0=signSource k A):
    (occupied B).c0=occupiedNative k A ∧
    B.c0*B.c0=1 ∧ (normalized B).c1=B.c0*(-((1/2:ℂ)•(defect B).c1))+B.c1 ∧
    (normalized B).c2=B.c0*(-((1/2:ℂ)•(defect B).c2)+(3/8:ℂ)•((defect B).c1*(defect B).c1))+
      B.c1*(-((1/2:ℂ)•(defect B).c1))+B.c2 := by
  have hB0:B.c0*B.c0=1:=by rw [hB,native_flat_defect k A h]
  obtain ⟨h0,h1,h2⟩:=normalized_coeffs B hB0
  refine ⟨?_,hB0,h1,h2⟩
  rw [(occupied_coeffs B hB0).1,hB,actual_native_flat_projector k A h]

end XuGap.ActualStationaryNativeProjectorRegister948
end
#print axioms XuGap.ActualStationaryNativeProjectorRegister948.actual_native_flat_projector
#print axioms XuGap.ActualStationaryNativeProjectorRegister948.actual_native_packet_base

import XuGap.ActualStationaryAPPhysicalProjection948

/-! The original AP cut and reflected spin chart preserve the full
stationary physical row/column weights, not only unweighted
spectral loss. Under admissible curvature same AP projection cost. -/
noncomputable section
namespace XuGap.ActualStationaryAPPhysicalWeighted948
open scoped Matrix BigOperators
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Slot Op)
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignDefect
open XuGap.ActualNativePhysicalSignSize XuGap.ActualNativeBandSignHaar
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryWeightedGramProduct948
open XuGap.ActualStationaryAPNativePath948 XuGap.ActualStationaryAPNativeDefect948
open XuGap.ActualStationaryAPPhysicalProjection948 XuGap.ActualStationaryAPPhysicalKernel948
open XuGap.ActualStationaryAPCutMatrix948
variable {n:ℕ} [NeZero n]

theorem ap_native_weighted_source (ap:Fin 4→Bool) (k:ℕ) (A:Config n):
    bound (fullWeight n) (apSignSource ap k A) (12*nativeMoment 0):=by
  let U:=apU ap (nativeU A)
  let B:=physicalSignKernel n k U
  exact ⟨flatten_row B _ (physicalSignKernel_row n k U (apU_norm ap _ (native_norm A))),
    flatten_col B _ (physicalSignKernel_col n k U (apU_norm ap _ (native_norm A)) (apU_star ap _ (native_star A)))⟩

theorem cut_pull_weighted (ap:Fin 4→Bool) (A:Matrix (FullIndex n) (FullIndex n) ℂ)
    (C:ℝ) (h:bound (fullWeight n) A C):
    bound (pullWeight (fullWeight n)) (cutMatrix ap (pullMatrix A)) C:=by
  constructor
  · intro i
    unfold cost
    simp_rw [cut_norm,pull_norm,pullWeight]
    calc
      _=∑ x:FullIndex n,fullWeight n (nativeSlot n i) x*‖A (nativeSlot n i) x‖:=
        Equiv.sum_comp (nativeSlot n) (fun x=>fullWeight n (nativeSlot n i) x*‖A (nativeSlot n i) x‖)
      _≤_:=h.1 (nativeSlot n i)
  · intro j
    unfold cost
    simp_rw [cut_norm,pull_norm,pullWeight]
    calc
      _=∑ x:FullIndex n,fullWeight n x (nativeSlot n j)*‖A x (nativeSlot n j)‖:=
        Equiv.sum_comp (nativeSlot n) (fun x=>fullWeight n x (nativeSlot n j)*‖A x (nativeSlot n j)‖)
      _≤_:=h.2 (nativeSlot n j)

theorem ap_physical_weighted_defect (ap:Fin 4→Bool) (k:ℕ) (A:Config n) (δ:ℝ)
    (hδ:0≤δ) (h:loops A δ):
    bound (pullWeight (fullWeight n)) (apPhysicalRaw ap k A*apPhysicalRaw ap k A-1) (loss δ):=by
  rw [ap_raw_defect]
  exact cut_pull_weighted ap _ _ (ap_weighted_defect ap k A δ hδ h)

end XuGap.ActualStationaryAPPhysicalWeighted948
end
#print axioms XuGap.ActualStationaryAPPhysicalWeighted948.ap_native_weighted_source
#print axioms XuGap.ActualStationaryAPPhysicalWeighted948.cut_pull_weighted
#print axioms XuGap.ActualStationaryAPPhysicalWeighted948.ap_physical_weighted_defect

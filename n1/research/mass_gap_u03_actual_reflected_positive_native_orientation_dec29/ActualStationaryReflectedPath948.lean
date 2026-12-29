import NativeStep
import XuGap.ActualNativePhysicalSignPath
import XuGap.ActualStationaryReflectedBandWidth948

/-! Actual signed all-coordinate path labels follow the LITERAL
third-axis reflection of neutralSite/nativeU. The same 24 orders,
same gauge links and seam, and winding displacement are retained. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedPath948
open scoped BigOperators Matrix
open Matrix
open XuGap.MagneticGrid
open XuGap.ActualNativeAxisOrder XuGap.ActualNativePhysicalSignPath
open XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualNativeHaarWeights XuGap.ActualMagneticSignedPaths
open XuGap.ActualFiniteSU2OverlapU01 (Site Config)
open XuGap.ActualU1AdjointAlgebraU01 (adMatrix)
open XuGap.ActualNativeSpinColorLift

theorem axisRun_turn (r:Index) (i:Fin 4):
    axisRun (turnA r) i=(axisRun r i).map turnStep := by
  unfold axisRun
  rw [List.map_replicate]
  by_cases hi:i=2
  · subst i
    by_cases hr:r 2=0
    · simp [turnA,hr]
    · by_cases h:0≤r 2
      · have hn:¬r 2≤0:=by omega
        simp [turnA,h,hn,turnStep,opposite]
      · have hn:r 2≤0:=by omega
        simp [turnA,h,hn,turnStep,opposite]
  · simp [turnA,turnStep,hi]

theorem orderWord_turn (r:Index) (σ:AxisOrder):
    orderWord (turnA r) σ=(orderWord r σ).map turnStep := by
  simp [orderWord,axisRun_turn,List.map_append]

variable {n:ℕ} [NeZero n]
def originalColorPath (A:Config n):Site n→List Step→Matrix (Fin 3) (Fin 3) ℂ
  | _,[]=>1
  | x,s::l=>adMatrix (carry A x s)*originalColorPath A (neighbor x s) l

theorem native_path_turn (A:Config n) (x:Site n) (l:List Step):
    matrixGridPath n (nativeU A) (neutralSite n x) (l.map turnStep)=originalColorPath A x l := by
  induction l generalizing x with
  | nil=>rfl
  | cons s l ih =>
    simp only [List.map_cons,matrixGridPath,originalColorPath,nativeU,
      Equiv.symm_apply_apply,turn_square,shift_neighbor,ih]

theorem native_order_turn (A:Config n) (x:Site n) (r:Index):
    matrixOrderTransport n (nativeU A) (neutralSite n x) (turnA r)=
      (1/24:ℂ) • ∑ σ:AxisOrder,originalColorPath A x (orderWord r σ) := by
  simp [matrixOrderTransport,orderWord_turn,native_path_turn]

end XuGap.ActualStationaryReflectedPath948
end
#print axioms XuGap.ActualStationaryReflectedPath948.axisRun_turn
#print axioms XuGap.ActualStationaryReflectedPath948.orderWord_turn
#print axioms XuGap.ActualStationaryReflectedPath948.native_path_turn
#print axioms XuGap.ActualStationaryReflectedPath948.native_order_turn

import XuGap.NativeReflectedPath947
import XuGap.NativeReflectedGrid947
import XuGap.NativeReflectedLiftConjugacy947
import XuGap.ActualNativeOrderedTransport
namespace XuGap.NativeReflectedAxisRoster947
noncomputable section
open scoped BigOperators
open XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedPath947
open XuGap.NativeReflectedGrid947 XuGap.ActualMagneticPathTransport XuGap.ActualMagneticSignedPaths
open XuGap.NativeSmoothBandRealDenom947 XuGap.ActualNativeAxisOrder
open XuGap.ActualNativeFinitePath XuGap.ActualNativeOrderedTransport XuGap.ActualNativeTorusWeight

theorem axisRun_reflect (r:Alias) (i:Fin 4):
    (axisRun r i).map reflStep=axisRun (reflAlias r) i:=by
  unfold axisRun
  rw [List.map_replicate]
  by_cases hi:i=2
  · subst i
    have hv:reflAlias r 2= -r 2:=rfl
    rw [hv,Int.natAbs_neg]
    change List.replicate (r 2).natAbs ((2:Fin 4),!(decide (0≤r 2)))=
      List.replicate (r 2).natAbs ((2:Fin 4),decide (0≤ -r 2))
    by_cases hz:r 2=0
    · rw [hz]
      rfl
    · by_cases hr:0≤r 2
      · have hn:¬0≤ -r 2:=by omega
        rw [decide_eq_true hr,decide_eq_false hn]
        rfl
      · have hn:0≤ -r 2:=by omega
        rw [decide_eq_false hr,decide_eq_true hn]
        rfl
  · have hv:reflAlias r i=r i:=if_neg hi
    rw [hv]
    have he:reflStep (i,decide (0≤r i))=(i,decide (0≤r i)):=if_neg hi
    rw [he]

/-- Exact same original shortest ordered axis run word under one
axis reflection. Every original axis order remains the same and
its original multiplicity is retained. -/
theorem orderedAxisWord_reflect (r:Alias) (σ:AxisOrder):
    (orderWord r σ).map reflStep=orderWord (reflAlias r) σ:=by
  simp only [orderWord,List.map_append,axisRun_reflect]

theorem torusShift_reflect (n:ℕ) (x:Grid n) (r:Alias):
    rGrid (torusShift n x r)=torusShift n (rGrid x) (reflAlias r):=by
  change rGrid (x+reduce r)=rGrid x+reduce (reflAlias r)
  rw [rGrid_add,reduce_reflect]

theorem reflected_grid_path {A:Type*} [NormedRing A] [NormOneClass A] {n:ℕ}
    (U:Grid n→Step→A) (x:Grid n) (l:List Step):
    gridPath n (fun y a=>U (rGrid y) (reflStep a)) x l=
      gridPath n U (rGrid x) (l.map reflStep):=by
  induction l generalizing x with
  | nil=>rfl
  | cons a l ih=>
      change U (rGrid x) (reflStep a)*gridPath n (fun y a=>U (rGrid y) (reflStep a))
        (torusShift n x (stepVector a)) l=
        U (rGrid x) (reflStep a)*gridPath n U
          (torusShift n (rGrid x) (stepVector (reflStep a))) (l.map reflStep)
      rw [ih,torusShift_reflect,←reflStep_vector]

/-- The genuine original axis average commutes exact reflected
signed grid words and same physical color edge, preserving all24
orders and zero-length multiplicity. -/
theorem orderTransport_reflect {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℂ A] {n:ℕ}
    (U:Grid n→Step→A) (r:Alias) (x:Grid n):
    orderTransport n (fun y a=>U (rGrid y) (reflStep a)) x r=
      orderTransport n U (rGrid x) (reflAlias r):=by
  unfold orderTransport
  apply congrArg (fun f:AxisOrder→A=>ActualNativeOrderAverage.avgOrders f)
  funext σ
  rw [reflected_grid_path U x (orderWord r σ),orderedAxisWord_reflect]

end
end XuGap.NativeReflectedAxisRoster947
#print axioms XuGap.NativeReflectedAxisRoster947.axisRun_reflect
#print axioms XuGap.NativeReflectedAxisRoster947.orderedAxisWord_reflect
#print axioms XuGap.NativeReflectedAxisRoster947.torusShift_reflect
#print axioms XuGap.NativeReflectedAxisRoster947.reflected_grid_path
#print axioms XuGap.NativeReflectedAxisRoster947.orderTransport_reflect

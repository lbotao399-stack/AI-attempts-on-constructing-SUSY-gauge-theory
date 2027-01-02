import Step05ActualNativeActualDirectChildWeightedReceiver432
import Step05ActualNativeMeshReadPredecessor432

/-! The actual original C3 link-cover limit inherits a genuine finite
local Ward identity on either nonanchor slot, using only the finite
four positive/negative predecessor terms. The same MeshRead sequence
and its Cauchy limit are retained. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Topology
open Filter
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable (step:ActualOrdinaryHistoryStep)
local notation "Mesh"=>RawTopOriginalOrdinaryMesh432 (Patch:=Patch) (Order:=Order) (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step

theorem rawTopNativeActualC3MeshLimitWard432(steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (meshes:ℕ→Mesh)(old3:RawTopDirectC3Bank432)
    (hC:∀z i c,CauchySeq (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c))
    (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3)(s:Fin 2)
    (hWard:∀ᶠ n:ℕ in atTop,
      (∑μ:Fin 4, (rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z (Function.update i s.castSucc μ) c-
        rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ)))
          (Function.update i s.castSucc μ) c))=0):
    let K:RawTopOriginalC3LinkCover432:=fun z i c=>limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c)
    (∑μ:Fin 4,(K z (Function.update i s.castSucc μ) c-
      K (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ))) (Function.update i s.castSucc μ) c))=0:=by
  intro K
  have hL:Tendsto (fun n:ℕ=>∑μ:Fin 4,(rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z (Function.update i s.castSucc μ) c-
        rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ)))
          (Function.update i s.castSucc μ) c)) atTop
      (𝓝 (∑μ:Fin 4,(K z (Function.update i s.castSucc μ) c-
        K (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ))) (Function.update i s.castSucc μ) c))) :=by
    apply tendsto_finset_sum
    intro μ _
    exact (hC z (Function.update i s.castSucc μ) c).tendsto_limUnder.sub
      (hC (Function.update z s (rawTopNativeLiftedStepEnd432 (z s) (.inr μ))) (Function.update i s.castSucc μ) c).tendsto_limUnder
  exact tendsto_nhds_unique hL (tendsto_const_nhds.congr' (hWard.mono (fun _ h=>h.symm)))
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3MeshLimitWard432

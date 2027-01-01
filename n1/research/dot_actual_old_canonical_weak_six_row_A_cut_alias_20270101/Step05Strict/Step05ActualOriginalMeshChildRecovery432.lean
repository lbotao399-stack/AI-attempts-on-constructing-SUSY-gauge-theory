import Step05ActualOriginalMeshAliasRecovery432

/-! Exact actual direct-child registration client. K3 and K4
are the physical universal anchored covers supplied by the
same-source periodicity theorem, not fitted callbacks. Recovery
is sequential: the quartic physical read uses the fresh cubic
bank recovered from the exact same meshes. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Filter
open scoped Topology
variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable (step:ActualOrdinaryHistoryStep)
local notation "Mesh" => RawTopOriginalOrdinaryMesh432 (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step

theorem rawTopActualOriginalRecoveredC3_432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)(old3:RawTopDirectC3Bank432)
    (K3:RawTopOriginalC3LinkCover432)
    (hg:Tendsto (fun n=>(meshes n).M.val) atTop atTop)
    (hK:∀i c,Summable (fun z=>‖K3 z i c‖))
    (hperiod:∀z i c,∀ᶠ n in atTop,
      rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c=
      rawTopActualAliasSum432 (fun x=>K3 x i c) (meshes n).M.val z):
    (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row
      (meshes n) old3 z i c))=K3:=by
  funext z i c
  exact rawTopRegisteredActualMeshRecovery432 _ hg _ (hK i c)
    (fun n x=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 x i c) z (hperiod z i c)

theorem rawTopActualOriginalRecoveredC4_432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)(old3 new3:RawTopDirectC3Bank432)
    (old4:RawTopDirectC4Bank432)(K4:RawTopOriginalC4LinkCover432)
    (hg:Tendsto (fun n=>(meshes n).M.val) atTop atTop)
    (hK:∀i c,Summable (fun z=>‖K4 z i c‖))
    (hperiod:∀z i c,∀ᶠ n in atTop,
      rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 z i c=
      rawTopActualAliasSum432 (fun x=>K4 x i c) (meshes n).M.val z):
    (fun z i c=>limUnder atTop (fun n=>rawTopOriginalC4MeshRead432 step steps row
      (meshes n) old3 new3 old4 z i c))=K4:=by
  funext z i c
  exact rawTopRegisteredActualMeshRecovery432 _ hg _ (hK i c)
    (fun n x=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 x i c) z (hperiod z i c)

theorem rawTopActualOriginalRecoveredChild432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)(old3:RawTopDirectC3Bank432)
    (old4:RawTopDirectC4Bank432)(K3:RawTopOriginalC3LinkCover432)(K4:RawTopOriginalC4LinkCover432)
    (hg:Tendsto (fun n=>(meshes n).M.val) atTop atTop)
    (hK3:∀i c,Summable (fun z=>‖K3 z i c‖))
    (hK4:∀i c,Summable (fun z=>‖K4 z i c‖))
    (hperiod3:∀z i c,∀ᶠ n in atTop,
      rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c=
      rawTopActualAliasSum432 (fun x=>K3 x i c) (meshes n).M.val z)
    (hperiod4:∀z i c,∀ᶠ n in atTop,
      rawTopOriginalC4MeshRead432 step steps row (meshes n) old3
        (rawTopOriginalC3Lifted432 K3) old4 z i c=
      rawTopActualAliasSum432 (fun x=>K4 x i c) (meshes n).M.val z):
    rawTopOriginalDirectChild432 step steps row meshes old3 old4=
      (rawTopOriginalC3Lifted432 K3,rawTopOriginalC4Lifted432 K4):=by
  have h3:=rawTopActualOriginalRecoveredC3_432 step steps row meshes old3 K3 hg hK3 hperiod3
  have h4:=rawTopActualOriginalRecoveredC4_432 step steps row meshes old3
     (rawTopOriginalC3Lifted432 K3) old4 K4 hg hK4 hperiod4
  unfold rawTopOriginalDirectChild432
  dsimp only
  rw [h3,h4]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalRecoveredC3_432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalRecoveredC4_432
#print axioms Step17Source.Occupied.Marked.rawTopActualOriginalRecoveredChild432

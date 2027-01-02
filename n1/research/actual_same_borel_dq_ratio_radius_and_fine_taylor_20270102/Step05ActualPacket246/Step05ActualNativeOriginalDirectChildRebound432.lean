import Step05ActualNativeOriginalEmitterUnified432
import ActualStationaryC3C4CoupledLaurentTensor432

/-! Actual direct original cubic/quartic output residual and
literal complete ordinal mesh source. Existing original
coupled Laurent contraction is reused on the same numbered
HistTwo finite face sets, not rebuilt from an unrelated
fit. The finite family is the genuine original regulated
mesh family; absolute cover and Ward convergence receipts
still must be proved. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualOldReverseRawTaggedPredictor432 XuGap.ActualPhysicalFlatSymbolEntry851
open Filter
open scoped BigOperators Matrix Topology

def rawTopOriginalOutputRow432(row:ActualOrdinaryRowConstants):ActualOrdinaryRowConstants:=
  {row with σfine:=row.σout,cdfine:=row.cdout,fineRoot:=row.outRoot}

/-- Original universal anchored link tensor indexed by true
integer relative shifts and literal numbered axes/color. -/
abbrev RawTopOriginalC3LinkCover432:=
  (Fin 2→LiftVector)→(Fin 3→Fin 4)→(Fin 3→Fin 3)→ℝ
abbrev RawTopOriginalC4LinkCover432:=
  (Fin 3→LiftVector)→(Fin 4→Fin 4)→(Fin 4→Fin 3)→ℝ

def rawTopOriginalC3LinkTensor432(K:RawTopOriginalC3LinkCover432)
    (c:Fin 3→Fin 3):ActualStationaryTensorExterior432 2:=
  fun n S=>∑a:Fin 3→Fin 4,if ∀j,S j={a j} then K (fun i μ=>n (i,μ)) a c else 0

def rawTopOriginalC4LinkTensor432(K:RawTopOriginalC4LinkCover432)
    (c:Fin 4→Fin 3):ActualStationaryTensorExterior432 3:=
  fun n S=>∑a:Fin 4→Fin 4,if ∀j,S j={a j} then K (fun i μ=>n (i,μ)) a c else 0

def rawTopOriginalC3Lifted432(K:RawTopOriginalC3LinkCover432):RawTopDirectC3Bank432:=
  fun z f c=>actualStationaryC3CoupledLaurentLift432 (rawTopOriginalC3LinkTensor432 K c)
    (fun g=>z g.1 g.2) (fun j=>(f j).val)

def rawTopOriginalC4Lifted432(K:RawTopOriginalC4LinkCover432):RawTopDirectC4Bank432:=
  fun z f c=>actualStationaryC4CoupledLaurentLift432 (rawTopOriginalC4LinkTensor432 K c)
    (fun g=>z g.1 g.2) (fun j=>(f j).val)

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]

/-- Genuine one original ordinary mesh on the fixed same step,
with complete original raw predictor geometry. The fields are
the actual registered physical roster, not numerical P3/P4
callback functions. True shared-site parent/periodization and
protected derivative contracts are separate theorems. -/
structure RawTopOriginalOrdinaryMesh432(step:ActualOrdinaryHistoryStep) where
  N:ℕ+
  M:ℕ+
  ratio:N.val=step.L*M.val
  cutF:RawTopOrdinaryCoordinate432 N
  cutC:RawTopOrdinaryCoordinate432 M
  G:RawPredictorGeometry (n:=N.val) (m:=M.val) (Patch:=Patch) (Order:=Order)
    (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step.J
  hL:G.L=step.L
  radius:ℝ
  tagA:Site M.val→TagA
  tagB:Link M.val→TagB
  hδ:G.δQ≤1

variable (step:ActualOrdinaryHistoryStep)
local notation "Mesh" => RawTopOriginalOrdinaryMesh432
  (Patch:=Patch) (Order:=Order) (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step

/-- Exact true stationary cubic minus actual SAME outgoing
base with appended ordinary history. No outgoing soft noise
and no previous hard2 bank. -/
def rawTopOriginalC3Residual432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (D:Mesh)(old3:RawTopDirectC3Bank432)
    (B:RawTopPhysicalPotential432 D.M.val):ℝ:=
  letI : NeZero D.M.val:=⟨D.M.ne_zero⟩
  rawTopOriginalNativeOutputCubic432 D.N D.M D.G D.radius D.tagA D.tagB D.hδ
    steps step row D.cutF old3 B-
  rawTopOrdinaryFineP3_432 D.M (steps++[step]) (rawTopOriginalOutputRow432 row)
    D.cutC 0 B

/-- Exact true stationary quartic minus same outgoing base and
the FRESH C3 canonical transport quartic exactly once. -/
def rawTopOriginalC4Residual432
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (D:Mesh)(old3 new3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (B:RawTopPhysicalPotential432 D.M.val):ℝ:=
  letI : NeZero D.M.val:=⟨D.M.ne_zero⟩
  rawTopOriginalNativeOutputQuartic432 D.N D.M D.G D.radius D.tagA D.tagB D.hδ
    steps step row D.cutF old3 old4 B-
  rawTopOrdinaryFineP4_432 D.M (steps++[step]) (rawTopOriginalOutputRow432 row)
    D.cutC 0 B-rawTopDirectC3Quartic432 D.M D.cutC 0 new3 B

/-- True physical native unit at the actual Paper relative
point in the same cut. This is inverse of coord+cut+1. -/
def rawTopOriginalMeshUnit432(D:Mesh)(z:LiftVector)(i:Fin 4)(a:Fin 3):
    RawTopPhysicalPotential432 D.M.val:=
  letI : NeZero D.M.val:=⟨D.M.ne_zero⟩
  let x:Site D.M.val:=actualA0OriginalNativeSiteOfCoord432
    (fun j=>(z j:ZMod D.M.val)-D.cutC j-1)
  fun e c=>if e=(x,i)∧c=a then 1 else 0

/-- Exact numbered inclusion/exclusion polarization of the
complete stationary scalar. Coincident coordinates do not
erase any slot. The n! factor matches symmetric polarization
equal to the homogeneous polynomial on equal inputs. -/
def rawTopOriginalPolarized432 {k:ℕ}{m:ℕ}[NeZero m]
    (P:RawTopPhysicalPotential432 m→ℝ)(B:Fin k→RawTopPhysicalPotential432 m):ℝ:=
  (∑S:Finset (Fin k),(-1:ℝ)^(k-S.card)*P (fun e c=>∑j∈S,B j e c))/
    (Nat.factorial k:ℝ)

def rawTopOriginalC3MeshRead432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(D:Mesh)(old3:RawTopDirectC3Bank432)
    (z:Fin 2→LiftVector)(i:Fin 3→Fin 4)(c:Fin 3→Fin 3):ℝ:=
  letI : NeZero D.M.val:=⟨D.M.ne_zero⟩
  rawTopOriginalPolarized432 (rawTopOriginalC3Residual432 step steps row D old3)
    (fun j=>rawTopOriginalMeshUnit432 step D
      (if hj:j.val<2 then z ⟨j.val,hj⟩ else 0) (i j) (c j))

def rawTopOriginalC4MeshRead432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(D:Mesh)(old3 new3:RawTopDirectC3Bank432)
    (old4:RawTopDirectC4Bank432)
    (z:Fin 3→LiftVector)(i:Fin 4→Fin 4)(c:Fin 4→Fin 3):ℝ:=
  letI : NeZero D.M.val:=⟨D.M.ne_zero⟩
  rawTopOriginalPolarized432 (rawTopOriginalC4Residual432 step steps row D old3 new3 old4)
    (fun j=>rawTopOriginalMeshUnit432 step D
      (if hj:j.val<3 then z ⟨j.val,hj⟩ else 0) (i j) (c j))

/-- Actual common chronological child; the full original
absolute Laurent cover convergence/periodization/closure must
register these mesh limits as the universal stationary source.
limUnder alone is not a proof of that source. -/
def rawTopOriginalDirectChild432(steps:List ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(meshes:ℕ→Mesh)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432):
    RawTopDirectC3Bank432×RawTopDirectC4Bank432:=
  let K3:RawTopOriginalC3LinkCover432:=fun z i c=>
    limUnder atTop (fun n=>rawTopOriginalC3MeshRead432 step steps row (meshes n) old3 z i c)
  let new3:=rawTopOriginalC3Lifted432 K3
  let K4:RawTopOriginalC4LinkCover432:=fun z i c=>
    limUnder atTop (fun n=>rawTopOriginalC4MeshRead432 step steps row (meshes n) old3 new3 old4 z i c)
  (new3,rawTopOriginalC4Lifted432 K4)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalC3MeshRead432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalC4MeshRead432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalDirectChild432

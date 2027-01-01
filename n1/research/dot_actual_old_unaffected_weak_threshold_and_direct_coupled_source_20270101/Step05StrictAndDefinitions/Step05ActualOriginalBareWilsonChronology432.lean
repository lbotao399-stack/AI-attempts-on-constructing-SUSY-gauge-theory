import Step05ActualOriginalOrdinaryDirectCoupledChild432
import Step05ActualOriginalOrdinaryFineCoefficientRegression432

/-! Literal original bare Wilson startup: compare the true Wilson
scalar Taylor coefficient to the actual primary bare row (same H,
sigma, cd and ell). C3/C4 are NOT initialized to zero. The actual
mesh convergence receipt remains a separate analytic obligation. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open Filter
open scoped BigOperators Topology

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

/-- The bare Wilson half-chord coefficient (degree <=4 exact),
all actual physical positive faces and colors, not sine-only. -/
def rawTopOriginalBareWilsonChannel432(A:RawTopPhysicalPotential432 N.val)(k:ℕ):ℝ:=
  ∑x:Site N.val,∑p:HistTwo,
    rawTopPhysicalWilsonHalfCoeff432 (fun l a=>rawTopOrdinaryPhysicalFineTaylorF432 N A (x,p,a) l) k

/-- Exact signed ordinary averaging for the same bare gauge scalar. -/
def rawTopOriginalBareWilson432(cut:RawTopOrdinaryCoordinate432 N)(A:RawTopPhysicalPotential432 N.val)(k:ℕ):ℝ:=
  (∑h:RawTopOrdinarySignedChannel432,rawTopOriginalBareWilsonChannel432 N
    (rawTopOrdinarySignedPotential432 N cut 0 h A) k)/
    (Fintype.card RawTopOrdinarySignedChannel432:ℝ)

def rawTopOriginalBareC3Residual432(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (A:RawTopPhysicalPotential432 N.val):ℝ:=
  rawTopOriginalBareWilson432 N cut A 3-rawTopOrdinaryFineP3_432 N [] row cut 0 A

def rawTopOriginalBareC4Residual432(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (new3:RawTopDirectC3Bank432)(A:RawTopPhysicalPotential432 N.val):ℝ:=
  rawTopOriginalBareWilson432 N cut A 4-rawTopOrdinaryFineP4_432 N [] row cut 0 A-
    rawTopDirectC3Quartic432 N cut 0 new3 A

/-- Original bare physical unit at the actual Paper cut. -/
def rawTopOriginalBareMeshUnit432(cut:RawTopOrdinaryCoordinate432 N)(z:LiftVector)
    (i:Fin 4)(a:Fin 3):RawTopPhysicalPotential432 N.val:=
  let x:Site N.val:=rawTopOrdinaryNativeOfCoord432 N (fun j=>(z j:ZMod N.val)-cut j-1)
  fun e c=>if e=(x,i)∧c=a then 1 else 0

/-- This native startup uses the actual same unaltered bare
history [] and whole Wilson scalar. The future mesh theorem
must certify the genuine actual unaveraged universal bank. -/
def rawTopOriginalBareBank432(row:ActualOrdinaryRowConstants)
    (Ns:ℕ→ℕ+)(cuts:∀n,RawTopOrdinaryCoordinate432 (Ns n)):
    RawTopDirectC3Bank432×RawTopDirectC4Bank432:=
  let K3:RawTopOriginalC3LinkCover432:=fun z i c=>limUnder atTop (fun n=>
    letI : NeZero (Ns n).val:=⟨(Ns n).ne_zero⟩
    rawTopOriginalPolarized432 (rawTopOriginalBareC3Residual432 (Ns n) row (cuts n))
      (fun j=>rawTopOriginalBareMeshUnit432 (Ns n) (cuts n)
        (if hj:j.val<2 then z ⟨j.val,hj⟩ else 0) (i j) (c j)))
  let new3:=rawTopOriginalC3Lifted432 K3
  let K4:RawTopOriginalC4LinkCover432:=fun z i c=>limUnder atTop (fun n=>
    letI : NeZero (Ns n).val:=⟨(Ns n).ne_zero⟩
    rawTopOriginalPolarized432 (rawTopOriginalBareC4Residual432 (Ns n) row (cuts n) new3)
      (fun j=>rawTopOriginalBareMeshUnit432 (Ns n) (cuts n)
        (if hj:j.val<3 then z ⟨j.val,hj⟩ else 0) (i j) (c j)))
  (new3,rawTopOriginalC4Lifted432 K4)

variable {Patch Order TagA TagB Box Edge Face:Type}
  [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]

/-- Every actual next row carries its own complete original
mesh family, not an arbitrary numerical replacement for P3/P4.
The chronology appends that same step to exactly its prefix. -/
structure RawTopOriginalChronologicalStep432 where
  step:ActualOrdinaryHistoryStep
  row:ActualOrdinaryRowConstants
  meshes:ℕ→RawTopOriginalOrdinaryMesh432 (Patch:=Patch) (Order:=Order)
    (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) step

local notation "Stage" => RawTopOriginalChronologicalStep432 (Patch:=Patch) (Order:=Order)
    (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face)

/-- Literal chronological fold from the real bare Wilson
correction, keeping the true H history separately so the
stationary child always uses the preceding unaltered row. -/
def rawTopOriginalChronologicalBank432(row0:ActualOrdinaryRowConstants)
    (Ns:ℕ→ℕ+)(cuts:∀n,RawTopOrdinaryCoordinate432 (Ns n))(stages:List Stage):
    List ActualOrdinaryHistoryStep×(RawTopDirectC3Bank432×RawTopDirectC4Bank432):=
  stages.foldl (fun acc s=>(acc.1++[s.step],rawTopOriginalDirectChild432 s.step acc.1
    s.row s.meshes acc.2.1 acc.2.2)) ([],rawTopOriginalBareBank432 row0 Ns cuts)

end Step17Source.Occupied.Marked

import ActualIntrinsicStaticRegionalPostDecodeJan02
import ActualIntrinsicLocalGasKeyDecodeJan02
import ActualExplicitProvenanceChainFiberJan02
import ActualIntrinsicOwnerChartJan02

/-! Actual direct local native selected-bank header: all
numbered exponent copies, K/O and original first basis/mark
chain are computed from the immutable decoded local source.
No global admitted branch, outside key or completion
multiplicity. The actual canonical owner image is checked,
not replaced by a new owner type. The original local
factorial/guard/region/Wick registry then consumes this
exact native ordered bank. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open ActualExplicitProvenanceChainFiberJan02
noncomputable section
variable {G Chart RawSeed Own E K Ticket Basis Mark:Type}
 [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
 [DecidableEq RawSeed][DecidableEq Own][DecidableEq K][DecidableEq Ticket]
 [DecidableEq Basis][DecidableEq Mark]
variable (D SLog:ActualHeldPathFamily Chart G G)
local notation "DP"=>D.shape
local notation "SP"=>SLog.shape
local instance : Fintype (ActualPostGraphKey DP):=by
  letI:∀i j:G,Fintype (DP.Path i j):=DP.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SP):=by
  letI:∀i:G,Fintype (SP.Path i i):=fun i=>SP.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey DP):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SP):=Classical.decEq _
local notation "E0"=>ActualStageExponentKey DP SP E
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(E0×ℕ)))
local notation "First"=>Option (Code×Finset Basis×Finset Mark)
variable (rows:List (Code×List First))
local notation "ks"=>rows.map Prod.fst
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog ks

def actualIntrinsicDecodedOwnerKeysJan02:Finset (Finset RawSeed):=
  (ks.filterMap (fun k=>match k with | .inl o=>some o | _=>none)).toFinset

def actualIntrinsicDecodedKsetJan02:Finset K:=
  (ks.filterMap (fun k=>match k with | .inr (.inl k)=>some k | _=>none)).toFinset

def actualIntrinsicDecodedOsetJan02:Finset Ticket:=
  (ks.filterMap (fun k=>match k with
    | .inr (.inr (.inl (some p)))=>some p
    | _=>none)).toFinset

-- actualOwners is the actual full original selected owner
-- image from the canonical physical local seed completion;
-- rawOwner is its actual immutable raw-label projection.
-- No search over globally admitted visible coefficient data.
variable (actualOwners:Finset Own)(rawOwner:Own→Finset RawSeed)
def actualIntrinsicDecodedBsetJan02:Finset Own:=
  actualOwners.filter (fun o=>rawOwner o∈actualIntrinsicDecodedOwnerKeysJan02 D SLog rows)

local notation "BK"=>actualIntrinsicDecodedBsetJan02 D SLog rows actualOwners rawOwner
local notation "KK"=>actualIntrinsicDecodedKsetJan02 D SLog rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 D SLog rows
local notation "Bank"=>actualOccupiedSelectedBank mult BK KK OO
local notation "Native"=>ActualSelectedGasKey Bank
local notation "Role"=>ActualOldComponentInheritedRole432 (K:=K)(Optional:=Ticket) DP SP mult
local notation "Data"=>ActualIntrinsicFirstRoleDataJan02 (RawSeed:=RawSeed)(K:=K)(Ticket:=Ticket)
  (Basis:=Finset Basis)(Mark:=Mark) D SLog ks

/-- The actual native first/mark chains, retaining computed
local total mark and actual incoming basis union. Exact
ownership and original post/role alignment are finite
structural checks, not a new numerical factor. -/
structure ActualIntrinsicStaticLocalHeaderJan02 where
  keys:List Native
  distinct:keys.Nodup
  complete:keys.toFinset=Finset.univ
  originalCodes:keys.map (actualIntrinsicLocalGasEncodeJan02 mult BK KK OO rawOwner)=ks
  ownerKeysExact:BK.image rawOwner=actualIntrinsicDecodedOwnerKeysJan02 D SLog rows
  first:Data
  firstRolesExact:keys.filterMap (actualOldComponentInheritedRole432 DP SP mult BK KK OO)=first.roles
  firstPostExact:keys.map (actualOldSelectedPostRoleOfKey432 D SLog mult BK KK OO)=first.post
  marksDisjoint:first.firstMarks.Pairwise Disjoint
  basisDisjoint:first.firstBasis.Pairwise Disjoint

/-- Full direct local finite decoder. Original physical
source legality for K/O, region/whole-site and optional
arity is checked in its own next original primitive
recompiler, not inferred from finite membership here.
Every absent or malformed key fails; no filterMap over
rejected ticket/owner/ordinal. -/
def actualIntrinsicStaticLocalHeaderBuildJan02:
    Option (ActualIntrinsicStaticLocalHeaderJan02 D SLog rows actualOwners rawOwner):=by
  classical
  exact do
    let first←actualIntrinsicFirstRoleDataJan02 D SLog rows
    let keys←ks.mapM (actualIntrinsicLocalGasDecodeJan02 mult BK KK OO rawOwner)
    if h:keys.Nodup ∧ keys.toFinset=Finset.univ ∧
      keys.map (actualIntrinsicLocalGasEncodeJan02 mult BK KK OO rawOwner)=ks ∧
      BK.image rawOwner=actualIntrinsicDecodedOwnerKeysJan02 D SLog rows ∧
      keys.filterMap (actualOldComponentInheritedRole432 DP SP mult BK KK OO)=first.roles ∧
      keys.map (actualOldSelectedPostRoleOfKey432 D SLog mult BK KK OO)=first.post ∧
      first.firstMarks.Pairwise Disjoint ∧ first.firstBasis.Pairwise Disjoint then
      some ⟨keys,h.1,h.2.1,h.2.2.1,h.2.2.2.1,first,h.2.2.2.2.1,
        h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
    else none

variable (header:ActualIntrinsicStaticLocalHeaderJan02 D SLog rows actualOwners rawOwner)

def actualIntrinsicStaticLocalMarkUnionJan02:Finset Mark:=basisUnion header.first.firstMarks
def actualIntrinsicStaticLocalBasisUnionJan02:Finset Basis:=basisUnion header.first.firstBasis
def actualIntrinsicStaticLocalMarkChainJan02:List (Finset Mark×Finset Mark):=
  fromFirst header.first.firstMarks
def actualIntrinsicStaticLocalBasisChainJan02:List (Finset Basis×Finset Basis):=
  fromFirst header.first.firstBasis

theorem actualIntrinsicStaticLocalMarkChainValidJan02:
    valid (actualIntrinsicStaticLocalMarkUnionJan02 D SLog rows actualOwners rawOwner header)
      (actualIntrinsicStaticLocalMarkChainJan02 D SLog rows actualOwners rawOwner header):=
  fromFirst_valid _ header.marksDisjoint

theorem actualIntrinsicStaticLocalBasisChainValidJan02:
    valid (actualIntrinsicStaticLocalBasisUnionJan02 D SLog rows actualOwners rawOwner header)
      (actualIntrinsicStaticLocalBasisChainJan02 D SLog rows actualOwners rawOwner header):=
  fromFirst_valid _ header.basisDisjoint

theorem actualIntrinsicStaticLocalHeaderAllJan02(k:Native):k∈header.keys:=by
  classical
  exact List.mem_toFinset.mp (by rw [header.complete];exact Finset.mem_univ _)

section PhysicalCanonical
open XuGap XuGap.NativeSchwartz XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
open XuGap.ActualOutputBadMagnitudeCoverage851
variable {N M:ℕ+}{Read J:Type}[Fintype J][Nonempty J][DecidableEq J]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "NS"=>XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "FS"=>XuGap.ActualFiniteSU2OverlapU01.Slot N.val
local notation "RawSeed0"=>RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
local instance : DecidableEq RawSeed0:=Classical.decEq _
variable [DecidableEq NS][DecidableEq (SignedSlot FS)]
variable {E1 K1 Ticket1 Mark1:Type}[Fintype E1][DecidableEq E1][DecidableEq K1]
 [DecidableEq Ticket1][DecidableEq Mark1]
variable (S:ActualExplicitClassicalGaugeCarrierJan02 N M Read J)
local notation "C"=>S.template.common
variable (V:Config M.val)(v:ActualPhysicalRowScalars)(cut:ℕ)(Qcopy:Config M.val)
variable (q:ActualIntrinsicSeedBitQueryJan02
  (F:=RegisteredFace N.val)(B:=RegisteredBond M.val)(Site:=NativeSite M.val))
variable (r:ℝ)
local notation "X"=>actualExplicitCopiedInputQJan02 S.template V v cut Qcopy actualFirstIdentityChannel432
local notation "Bad"=>actualOutputBadSites X
local notation "Seed"=>↥(actualChosenSeeds q.fineYes q.noiseYes Bad)
local notation "sites"=>generatedSeedSites X C.gaugeStep.L
  (id:NativeSite M.val→NativeSite M.val) q.fineYes q.noiseYes Bad
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable (D0 S0:ActualHeldPathFamily Chart NS NS)
local notation "Exp"=>ActualStageExponentKey D0.shape S0.shape E1
local notation "Code0"=>Finset RawSeed0⊕(K1⊕(Option Ticket1⊕(Exp×ℕ)))
local notation "First0"=>Option (Code0×Finset (SignedSlot FS)×Finset Mark1)
variable (localRows:List (Code0×List First0))

/-- Actual all-owner image from canonical local physical seed
completion, retaining every true output Bad(V) in the mask.
The header then selects only the requested local raw-owner
keys. This is not a decoded witness from the population of
globally admitted selected coefficients. -/
def actualIntrinsicPhysicalCanonicalHeaderJan02:
    Option (ActualIntrinsicStaticLocalHeaderJan02 D0 S0 localRows
      (Finset.univ.image (originalFullSeedOwner851 sites r))
      (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r)):=
  actualIntrinsicStaticLocalHeaderBuildJan02 D0 S0 localRows
    (Finset.univ.image (originalFullSeedOwner851 sites r))
    (actualIntrinsicCanonicalOwnerRawJan02 S V v cut Qcopy q r)

end PhysicalCanonical

end
end Step17Source.Occupied.Marked

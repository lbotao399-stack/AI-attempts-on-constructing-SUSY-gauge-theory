import ActualIntrinsicStaticNativeCarrierJan02
import ActualExplicitIntrinsicRegionalScalarKeyJan02
import ActualIntrinsicFirstRoleDecodeJan02

/-! Actual fixed potential static regional scalar labels. The
owner-set code erases the movable primary regional Fin rank.
Only actual original selected SLog paths are evaluated, after
a local dependent inverse. A missing owner gives structural
absence; there is no invented zero coefficient or fake rank.
The actual current primary key order is recovered from the
same original local source, not silently equated with static
owner-set order. Source-only pending native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G Seed E K Ticket Basis Mark:Type}
 [Fintype G][DecidableEq G][Fintype Seed][DecidableEq Seed]
 [Fintype E][DecidableEq E][DecidableEq K][DecidableEq Ticket]
variable (D B R S:PathMatrix G G)
local notation "SI"=>intrinsicScalarShape (Seed:=Seed) B R
local notation "ES"=>ActualStageExponentKey D SI E
local notation "EA"=>ActualStageExponentKey D S E
local notation "KS"=>Finset Seed⊕(K⊕(Option Ticket⊕(ES×ℕ)))
local notation "KA"=>Finset Seed⊕(K⊕(Option Ticket⊕(EA×ℕ)))
variable {q:ℕ}(P:Fin q→PathMatrix G G)
variable (owner:Fin q↪OwnerKey Seed)
variable (iso:∀ u i j,(P u).Path i j≃R.Path i j)
-- Actual current SLog uses the original base plus regional sigma path.
-- For the native reindexed actual selected bank this split is literal refl.
variable (split:∀i j,S.Path i j≃B.Path i j⊕(Σu:Fin q,(P u).Path i j))

def actualIntrinsicScalarKeyEncodeJan02(i:G)(p:S.Path i i):SI.Path i i:=
  encodeScalar B R P owner iso i i (split i i p)

def actualIntrinsicScalarKeyDecodeJan02(i:G)(p:SI.Path i i):Option (S.Path i i):=by
  classical
  exact if hp:p∈Set.range (encodeScalar B R P owner iso i i) then
    some ((split i i).symm (decodeScalar B R P owner iso i i p hp)) else none

theorem actualIntrinsicScalarKeyDecodeEncodeJan02(i:G)(p:S.Path i i):
    actualIntrinsicScalarKeyDecodeJan02 B R S P owner iso split i
      (actualIntrinsicScalarKeyEncodeJan02 B R S P owner iso split i p)=some p:=by
  classical
  unfold actualIntrinsicScalarKeyDecodeJan02 actualIntrinsicScalarKeyEncodeJan02
  simp only [dif_pos (show encodeScalar B R P owner iso i i (split i i p)∈
    Set.range (encodeScalar B R P owner iso i i) from ⟨_,rfl⟩)]
  rw [decodeScalar_encode,Equiv.symm_apply_apply]

theorem actualIntrinsicScalarKeyEncodeDecodeJan02(i:G)(p:SI.Path i i)(v:S.Path i i)
    (h:actualIntrinsicScalarKeyDecodeJan02 B R S P owner iso split i p=some v):
    actualIntrinsicScalarKeyEncodeJan02 B R S P owner iso split i v=p:=by
  classical
  unfold actualIntrinsicScalarKeyDecodeJan02 at h
  split at h
  · rename_i hp
    have hv:=Option.some.inj h
    unfold actualIntrinsicScalarKeyEncodeJan02
    rw [←hv,Equiv.apply_symm_apply]
    exact Classical.choose_spec hp
  · cases h

theorem actualIntrinsicScalarKeyAbsentJan02(i:G)(s:OwnerKey Seed)(p:R.Path i i)
    (h:s∉Set.range owner):
    actualIntrinsicScalarKeyDecodeJan02 B R S P owner iso split i (.inr (s,p))=none:=by
  classical
  unfold actualIntrinsicScalarKeyDecodeJan02
  apply dif_neg
  intro hh
  exact h ((encodeScalarRange B R P owner iso i i (.inr (s,p))).mp hh)

/-- Old E and D are literal unchanged physical labels; only
the closed scalar path carries a movable region identifier. -/
def actualIntrinsicStageExponentDecodeJan02:ES→Option EA
  | .inl e=>some (.inl e)
  | .inr (.inl d)=>some (.inr (.inl d))
  | .inr (.inr ⟨i,p⟩)=>
      (actualIntrinsicScalarKeyDecodeJan02 B R S P owner iso split i p).map
        (fun p=>.inr (.inr ⟨i,p⟩))

def actualIntrinsicStageExponentEncodeJan02:EA→ES
  | .inl e=>.inl e
  | .inr (.inl d)=>.inr (.inl d)
  | .inr (.inr ⟨i,p⟩)=>.inr (.inr ⟨i,actualIntrinsicScalarKeyEncodeJan02 B R S P owner iso split i p⟩)

theorem actualIntrinsicStageExponentDecodeEncodeJan02(e:EA):
    actualIntrinsicStageExponentDecodeJan02 D B R S P owner iso split
      (actualIntrinsicStageExponentEncodeJan02 D B R S P owner iso split e)=some e:=by
  rcases e with e|d|⟨i,p⟩
  · rfl
  · rfl
  · simp [actualIntrinsicStageExponentDecodeJan02,actualIntrinsicStageExponentEncodeJan02,
      actualIntrinsicScalarKeyDecodeEncodeJan02]

def actualIntrinsicStaticKeyDecodeJan02:KS→Option KA
  | .inl s=>some (.inl s)
  | .inr (.inl k)=>some (.inr (.inl k))
  | .inr (.inr (.inl t))=>some (.inr (.inr (.inl t)))
  | .inr (.inr (.inr (e,j)))=>
      (actualIntrinsicStageExponentDecodeJan02 D B R S P owner iso split e).map
        (fun e=>.inr (.inr (.inr (e,j))))

def actualIntrinsicStaticKeyEncodeJan02:KA→KS
  | .inl s=>.inl s
  | .inr (.inl k)=>.inr (.inl k)
  | .inr (.inr (.inl t))=>.inr (.inr (.inl t))
  | .inr (.inr (.inr (e,j)))=>.inr (.inr (.inr
    (actualIntrinsicStageExponentEncodeJan02 D B R S P owner iso split e,j)))

theorem actualIntrinsicStaticKeyDecodeEncodeJan02(k:KA):
    actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split
      (actualIntrinsicStaticKeyEncodeJan02 D B R S P owner iso split k)=some k:=by
  rcases k with s|k|t|⟨e,j⟩
  · rfl
  · rfl
  · rfl
  · simp [actualIntrinsicStaticKeyDecodeJan02,actualIntrinsicStaticKeyEncodeJan02,
      actualIntrinsicStageExponentDecodeEncodeJan02]

theorem actualIntrinsicStageExponentEncodeDecodeJan02(e:ES)(u:EA)
    (h:actualIntrinsicStageExponentDecodeJan02 D B R S P owner iso split e=some u):
    actualIntrinsicStageExponentEncodeJan02 D B R S P owner iso split u=e:=by
  rcases e with e|d|⟨i,p⟩
  · simp [actualIntrinsicStageExponentDecodeJan02] at h
    subst u
    rfl
  · simp [actualIntrinsicStageExponentDecodeJan02] at h
    subst u
    rfl
  · unfold actualIntrinsicStageExponentDecodeJan02 at h
    cases hp:actualIntrinsicScalarKeyDecodeJan02 B R S P owner iso split i p with
    | none=>simp [hp] at h
    | some v=>
      simp [hp] at h
      subst u
      simp [actualIntrinsicStageExponentEncodeJan02,
        actualIntrinsicScalarKeyEncodeDecodeJan02 B R S P owner iso split i p v hp]

theorem actualIntrinsicStaticKeyEncodeDecodeJan02(k:KS)(u:KA)
    (h:actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split k=some u):
    actualIntrinsicStaticKeyEncodeJan02 D B R S P owner iso split u=k:=by
  rcases k with s|k|t|⟨e,j⟩
  · simp [actualIntrinsicStaticKeyDecodeJan02] at h
    subst u
    rfl
  · simp [actualIntrinsicStaticKeyDecodeJan02] at h
    subst u
    rfl
  · simp [actualIntrinsicStaticKeyDecodeJan02] at h
    subst u
    rfl
  · unfold actualIntrinsicStaticKeyDecodeJan02 at h
    cases he:actualIntrinsicStageExponentDecodeJan02 D B R S P owner iso split e with
    | none=>simp [he] at h
    | some v=>
      simp [he] at h
      subst u
      simp [actualIntrinsicStaticKeyEncodeJan02,
        actualIntrinsicStageExponentEncodeDecodeJan02 D B R S P owner iso split e v he]

theorem actualIntrinsicStaticKeyDecodedInjJan02(k l:KS)(u:KA)
    (hk:actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split k=some u)
    (hl:actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split l=some u):k=l:=
  (actualIntrinsicStaticKeyEncodeDecodeJan02 D B R S P owner iso split k u hk).symm.trans
    (actualIntrinsicStaticKeyEncodeDecodeJan02 D B R S P owner iso split l u hl)

/-- All original first records, including empty basis/mark
records and their outer/inner key, are decoded on the same
physical map. Rejected scalar owner never turns into a
different legal leaf. No filterMap over illegal keys. -/
def actualIntrinsicStaticFirstRecordDecodeJan02:
    Option (KS×Basis×Finset Mark)→Option (Option (KA×Basis×Finset Mark))
  | none=>some none
  | some (k,b,I)=>do
    let u←actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split k
    pure (some (u,b,I))

def actualIntrinsicStaticFirstEntryDecodeJan02:
    KS×List (Option (KS×Basis×Finset Mark))→Option
      (KA×List (Option (KA×Basis×Finset Mark)))
  | (k,ls)=>do
    let u←actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split k
    let rs←ls.mapM (actualIntrinsicStaticFirstRecordDecodeJan02 D B R S P owner iso split)
    pure (u,rs)

/-- Current actual local original key order must be applied
after decode. The supplied rank is the literal current
original complete key rank; the intrinsic static keys are
still kept for the immutable source identity. This is a
reordering of existing records, not enumeration of other
outside configurations. -/
def actualIntrinsicStaticFirstRowsLocalDecodeJan02
    (rank:KA→ℕ)(rows:List (KS×List (Option (KS×Basis×Finset Mark)))):
    Option (List (KA×List (Option (KA×Basis×Finset Mark)))):=do
  let ls←rows.mapM (actualIntrinsicStaticFirstEntryDecodeJan02 D B R S P owner iso split)
  pure (ls.mergeSort (fun a b=>rank a.1≤rank b.1))

/-- The actual per-key guard, mask query and rare ordinal
records stay attached to the original physical key after
the same dependent decoder. Their payload is not reparsed
by comparison of numeric values. Missing any key rejects
the whole local source row list. -/
def actualIntrinsicStaticKeyedPayloadDecodeJan02{Payload:Type}
    (rank:KA→ℕ)(rows:List (KS×Payload)):Option (List (KA×Payload)):=do
  let ls←rows.mapM (fun r=>do
    let k←actualIntrinsicStaticKeyDecodeJan02 D B R S P owner iso split r.1
    pure (k,r.2))
  pure (ls.mergeSort (fun a b=>rank a.1≤rank b.1))

section FixedRank
open Step17Source.Occupied.IntrinsicStageJan02
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
  infer_instance
local instance : Fintype (ActualClosedScalarKey SI):=by
  letI:∀i:G,Fintype (SI.Path i i):=fun i=>SI.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SI):=Classical.decEq _
variable (cut:ES→ℕ)(Kall:Finset K)(Tall:Finset Ticket)
local notation "R0"=>actualPhysicalCutoffRoster cut Kall Tall (Seed:=Seed)

/-- Actual original physical full-stage rank is fixed on
the immutable owner-coded roster before primary selection.
A current native key is ordered by its exact encoded
physical source identity, not current Fin q rank and not
an outside original global witness. -/
def actualIntrinsicStaticDecodedRankJan02(k:KA):ℕ:=
  actualPhysicalRank R0 (actualIntrinsicStaticKeyEncodeJan02 D B R S P owner iso split k)

def actualIntrinsicStaticFirstRowsFixedRankDecodeJan02
    (rows:List (KS×List (Option (KS×Basis×Finset Mark)))):
    Option (List (KA×List (Option (KA×Basis×Finset Mark)))):=
  actualIntrinsicStaticFirstRowsLocalDecodeJan02 D B R S P owner iso split
    (actualIntrinsicStaticDecodedRankJan02 D B R S P owner iso split cut Kall Tall) rows

end FixedRank

section NativeStatic
open Step17Source.Occupied.Reindex
open Step17Source.Occupied.IntrinsicStageJan02
open XuGap.ActualFiniteSU2OverlapU01
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "NS" => XuGap.ActualFiniteSU2OverlapU01.Slot M.val
local notation "PS" => Paper.ActualAuthorGeneratedExteriorRead432.Slot M
local notation "RawSeed" => RegisteredFace N.val⊕(RegisteredBond M.val⊕NativeSite M.val)
local instance : DecidableEq RawSeed:=Classical.decEq _

/-- The potential scalar shape is reindexed by the same
literal original Paper/native coarse slot equivalence
used by the actual post source. The regional parent R is
the original inert R/J reference shape; no current primary
Fin q appears in this carrier. -/
def actualIntrinsicStaticNativeRegionalScalarShapeJan02
    (cut:Paper.Lattice M)(B0 R0:PathMatrix PS PS):PathMatrix NS NS:=
  intrinsicScalarShape (Seed:=RawSeed)
    (actualFinitePathReindex432 B0 (actualOldNativeAuthorCoarseSlot432 M cut)
      (actualOldNativeAuthorCoarseSlot432 M cut))
    (actualFinitePathReindex432 R0 (actualOldNativeAuthorCoarseSlot432 M cut)
      (actualOldNativeAuthorCoarseSlot432 M cut))

variable {Key I E0 K0 Ticket0 Mark0:Type}
 [Fintype I][Nonempty I][DecidableEq I][Fintype E0][DecidableEq E0]
 [DecidableEq K0][DecidableEq Ticket0][Fintype Mark0][LinearOrder Mark0]
local notation "FS" => XuGap.ActualFiniteSU2OverlapU01.Slot N.val
variable [LinearOrder FS][LinearOrder (SignedSlot FS)][LinearOrder NS][LinearOrder (SignedSlot NS)]
variable (T:ActualOldOrdinaryStationaryPhysicalTemplate N M (ActualOldPhysicalRead432 N.val M.val) Key I)
variable (prior:ExplicitGraphState N)
variable (W0:ActualOldResolvedWick432 N M (ActualOldPhysicalRead432 N.val M.val))
variable (D0:PathMatrix NS NS)(B0 R0:PathMatrix PS PS)
local notation "S0"=>actualIntrinsicStaticNativeRegionalScalarShapeJan02 (N:=N) T.common.cutC B0 R0
local notation "Exp0"=>ActualStageExponentKey D0 S0 E0

/-- Actual fixed static native trace carrier. The physical
stage cutoff is now keyed by the true intrinsic scalar
path type, not the current selected regional ordinal.
The current selected SLog is used only by the local optional
decoder above. B0/R0 must be the literal original finite
base and reference-parent shape, not a numerical bank
chosen to fit this primary sector. -/
abbrev ActualIntrinsicStaticNativeRegionalLeafJan02
    (cut:Exp0→ℕ)(Kall:Finset K0)(Tall:Finset Ticket0)
    (R d ad bare tail:ℕ):Type:=
  ActualIntrinsicStaticNativeLeafJan02 (Mark:=Mark0) T prior W0 D0 S0 cut Kall Tall R d ad bare tail

end NativeStatic

end
end Step17Source.Occupied.Marked

import ActualFirstOriginalRowRootScalar432
import OriginalActualPhysicalFlatSymbolEntry851

/-! Complete literal direct/ell key enumeration for a finite
absolute series cutoff, common to raw Scl and row-root Jcl.
Short/long physical cut is a separate original parameter. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "K"=>ActualOldOutputSclKey432 M
local notation "H"=>ActualFirstSignedChannel432
local notation "P"=>RegisteredFace M.val

abbrev FirstRowRootDigit (T:ℕ):=Fin 4→Fin (2*T+1)
abbrev FirstRowRootColumnDigit (T:ℕ):=FirstRowRootDigit T×HistTwo

def firstRowRootColumnDecode (T:ℕ)(d:FirstRowRootColumnDigit T):ActualOldNativeEllColumn432:=
  (boundedLiftVector T d.1,d.2)

def firstRowRootRawEllKey (T:ℕ)(d:H×P×FirstRowRootColumnDigit T×FirstRowRootColumnDigit T):K:=
  .inl (.inr (d.1,d.2.1,firstRowRootColumnDecode T d.2.2.1,
    firstRowRootColumnDecode T d.2.2.2))

def firstRowRootEllLength (q r:ActualOldNativeEllColumn432):ℕ:=
  (actualOldNativeEllColumnPath432 q).length+
    (actualOldNativeEllColumnPath432 r).length

def firstRowRootDirectKeep:Finset K:=by
  classical
  exact (Finset.univ : Finset (H×P)).image (fun d=>.inl (.inl d))

def firstRowRootEllKeep (T:ℕ):Finset K:=by
  classical
  exact ((Finset.univ:Finset (H×P×FirstRowRootColumnDigit T×FirstRowRootColumnDigit T)).filter fun d=>
    firstRowRootEllLength (firstRowRootColumnDecode T d.2.2.1)
      (firstRowRootColumnDecode T d.2.2.2)≤T).image (firstRowRootRawEllKey T)

/-- Existing actual child C3/4 keys separately supplied from
their true complete child source. No arbitrary clipped C set. -/
def firstRowRootCompleteKeep (T:ℕ)
    (childKeep:Finset ((ActualClassicalC3CoverKey432 M×ActualStationaryHChannel)⊕
      (ActualClassicalC4CoverKey432 M×ActualStationaryHChannel))):Finset K:=by
  classical
  exact firstRowRootDirectKeep∪firstRowRootEllKeep T∪childKeep.image Sum.inr

end Step17Source.Occupied.Marked.OlderReferenceFirst

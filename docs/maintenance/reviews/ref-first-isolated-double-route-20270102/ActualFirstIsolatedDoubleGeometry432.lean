import ActualFirstWholePreUsed432
import ActualFirstPostBoxProbes432
import ActualFirstPostOwnerMaster432
import ActualFirstAugmentedDivisor432
import Mathlib.Tactic

/-! Actual one bare mark and its original one-slot path have TWO
neutral geometric keys, not the old one optional route. Genuine
short remote seed-query support is added before owner/Used, not a
new scalar factor or extra moving coordinate. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.NativeSchwartz
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed K Optional:Type}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (B:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
local notation "MarkBank"=>actualWickAugmentedBank B 1
local notation "Aug"=>actualWickAugmentedBank MarkBank 1
local notation "Key"=>ActualSelectedGasKey Aug

def firstIsolatedMarkKey432:Key:=
  actualWickAugmentedOldKey MarkBank 1 (actualWickAugmentedRouteKey B 1 0)

def firstIsolatedRouteKey432:Key:=actualWickAugmentedRouteKey MarkBank 1 0

/-- Exact original double decoder, with both neutral geometry
keys kept distinct from each old physical selected key. -/
def firstIsolatedDoubleDecode432(k:Key):((ActualSelectedGasKey B⊕Fin 1)⊕Fin 1):=
  match actualWickAugmentedDecode MarkBank 1 k with
  | .inl v=>.inl (actualWickAugmentedDecode B 1 v)
  | .inr i=>.inr i

theorem firstIsolatedDoubleDecodeMark432:
    firstIsolatedDoubleDecode432 B (firstIsolatedMarkKey432 B)=.inl (.inr 0):=by rfl

theorem firstIsolatedDoubleDecodeRoute432:
    firstIsolatedDoubleDecode432 B (firstIsolatedRouteKey432 B)=.inr 0:=by rfl

/-- No real old occurrence in a component means any key is
exactly its bare marker or its one route; not an inference
from no B alone. -/
theorem firstIsolatedOnlyGeometryKey432(k:Key)
    (hNo:∀v:ActualSelectedGasKey B,firstIsolatedDoubleDecode432 B k≠.inl (.inl v)):
    k=firstIsolatedMarkKey432 B∨k=firstIsolatedRouteKey432 B:=by
  classical
  rcases k with ⟨k,hk⟩
  rcases k with s|⟨p|⟨⟨o|i⟩|j⟩⟩
  · exact False.elim (hNo _ rfl)
  · exact False.elim (hNo _ rfl)
  · exact False.elim (hNo _ rfl)
  · left
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    apply Subtype.ext
    rfl
  · right
    have hj:j=0:=Subsingleton.elim _ _
    subst j
    apply Subtype.ext
    rfl

variable (L:ℕ)(cutN:Paper.Lattice N)(D:Key→ActualOutputDecoratedRead N M)
local notation "Comp"=>ActualPhysicalComponent N M L cutN Aug D
local notation "cp"=>actualPhysicalComponentOf N M L cutN Aug D

/-- Exact actual mark/route component based at the original
shared origin. Choose the component of the literal route. -/
theorem firstIsolatedDoubleGeometryComponent432
    (hJoin:∃a:NativeSite M.val,
      a∈projectedDecoratedSupport N M L cutN (D (firstIsolatedMarkKey432 B))∧
      a∈projectedDecoratedSupport N M L cutN (D (firstIsolatedRouteKey432 B)))
    (hNo:∀k∈(cp (firstIsolatedRouteKey432 B)).1,∀v:ActualSelectedGasKey B,
      firstIsolatedDoubleDecode432 B k≠.inl (.inl v)):
    (cp (firstIsolatedRouteKey432 B)).1={firstIsolatedMarkKey432 B,firstIsolatedRouteKey432 B}:=by
  classical
  obtain ⟨a,ha,hb⟩:=hJoin
  have hcp:cp (firstIsolatedMarkKey432 B)=cp (firstIsolatedRouteKey432 B):=
    (actualPhysicalComponentOf_exact N M L cutN Aug D _ _).mpr
      (actualProjectedSharedRead_join N M L cutN D _ _ a ha hb)
  have hm:firstIsolatedMarkKey432 B∈(cp (firstIsolatedRouteKey432 B)).1:=by
    rw [←hcp]
    exact actualSelectedGasComponent_self N M L cutN Aug D _
  have hr:firstIsolatedRouteKey432 B∈(cp (firstIsolatedRouteKey432 B)).1:=
    actualSelectedGasComponent_self N M L cutN Aug D _
  ext k
  constructor
  · intro hk
    simpa only [Finset.mem_insert,Finset.mem_singleton] using firstIsolatedOnlyGeometryKey432 B k (hNo k hk)
  · intro hk
    rcases Finset.mem_insert.mp hk with h|h
    · rw [h];exact hm
    · rw [Finset.mem_singleton.mp h];exact hr

/-- Explicit true remote seed-query halo. This is a structural
query of the already chosen original seed inventory. No physical
matrix value or moving Z is added by this test alone. -/
def firstIsolatedRemoteSeedQuery432(a:NativeSite M.val)(b:ℕ):Finset(NativeSite M.val):=by
  classical
  exact Finset.univ.filter fun x=>nativeSupDist a x≤600*b

variable {I:Type}[Fintype I][DecidableEq I]
local notation "Rec"=>ActualFirstCompleteSupportRecord432 N M (I:=I)
/-- Literal short route gets its actual complete numerical box
and original structural remote seed test BEFORE owner/Used.
Long route retains original complete path, without this box. -/
def firstIsolatedShortRouteGuard432(short:Bool)(a:NativeSite M.val)(R b:ℕ)
    (cutF:Paper.Lattice(N*2))(s:Rec):Rec:=
  if short then
    let p:=firstActualPostBoxSupport432 N M L cutF cutN a R s
    {p with structural:=p.structural∪firstIsolatedRemoteSeedQuery432 a b}
  else s

end Step17Source.Occupied.Marked.OlderReferenceFirst

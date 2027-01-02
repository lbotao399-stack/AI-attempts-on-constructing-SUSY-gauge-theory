import ActualIntrinsicStaticLocalBankHeaderJan02
import ActualIntrinsicCompatibleFamilyStageSelectionJan02

/-! The actual successful local header already enumerates all native
original selected gas keys and exactly the original physical codes.
Consequently every actual exponent's numbered physical labels are
a literal prefix. This is the premise of direct family stage selection,
not an extra independent source legality check. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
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
local notation "Ex"=>ActualStageExponentKey DP SP E
local notation "Code"=>Finset RawSeed⊕(K⊕(Option Ticket⊕(Ex×ℕ)))
local notation "First"=>Option (Code×Finset Basis×Finset Mark)
variable (rows:List (Code×List First))
local notation "ks"=>rows.map Prod.fst
local notation "mult"=>actualIntrinsicLocalMultiplicityJan02 D SLog ks
variable (actualOwners:Finset Own)(rawOwner:Own→Finset RawSeed)
local notation "BK"=>actualIntrinsicDecodedBsetJan02 D SLog rows actualOwners rawOwner
local notation "KK"=>actualIntrinsicDecodedKsetJan02 D SLog rows
local notation "OO"=>actualIntrinsicDecodedOsetJan02 D SLog rows
local notation "Bank"=>actualOccupiedSelectedBank mult BK KK OO
local notation "Native"=>ActualSelectedGasKey Bank
variable (header:ActualIntrinsicStaticLocalHeaderJan02 D SLog rows actualOwners rawOwner)

theorem actualIntrinsicHeaderPhysicalCopyPrefixJan02(e:Ex)(i:ℕ):
    (.inr (.inr (.inr (e,i))):Code)∈ks.toFinset↔i<mult e:=by
  classical
  rw [←header.originalCodes]
  simp only [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨k,hk,he⟩
    rcases hval:k.val with o|⟨q|⟨p|⟨a,j⟩⟩⟩ <;>
      simp [actualIntrinsicLocalGasEncodeJan02,hval] at he
    obtain ⟨he,hj⟩:=he
    subst a
    exact hj ▸ j.isLt
  · intro hi
    let k:Native:=actualIncomingCopyKey mult BK KK OO e ⟨i,hi⟩
    have hk:k∈header.keys:=List.mem_toFinset.mp
      (header.complete.symm ▸ Finset.mem_univ k)
    exact ⟨k,hk,rfl⟩

/-- The original local header's physical roster is its exact input
code list, even when another global component later has further
K/O or numbered E/D/SL factors. -/
theorem actualIntrinsicHeaderPhysicalRosterJan02:
    (header.keys.map (actualIntrinsicLocalGasEncodeJan02 mult BK KK OO rawOwner)).toFinset=
      ks.toFinset:=congrArg List.toFinset header.originalCodes

end
end Step17Source.Occupied.Marked

import Step05ActualNativeSignedPolarBasis432
import Step05ActualNativeNumberedTensorForce432

/-! Exact full signed-channel reindex of any genuine physical
numbered stored tensor. Each old occurrence is sent through the
actual signed positive/predecessor slot map and retains its actual
sign. The original root remains the same signed-channel root.
The signed-channel average may subsequently use this exact identity
for the original direct F/E and inherited C3/C4 banks. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
variable (N:ℕ+)
local instance :NeZero N.val:=⟨N.ne_zero⟩
local notation "S"=>RawTopNativePhysicalJetSlot432 N.val
local notation "V"=>RawTopPhysicalPotential432 N.val

def rawTopNativeSignedTensorPullback432{k:ℕ}{R:Type}(T:R→(Fin k→S)→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(x:R)(q:Fin k→S):ℝ:=
  let E:=rawTopNativeSignedStoredSlotEquiv432 N cut center h
  let r:=fun j=>E.symm (q j)
  T x r * ∏j:Fin k,(if h.2 (r j).1.2 then 1 else -1:ℝ)

theorem rawTopNativeSignedTensorPolynomial432{k:ℕ}{R:Type}[Fintype R](T:R→(Fin k→S)→ℝ)
    (cut center:RawTopOrdinaryCoordinate432 N)(h:RawTopOrdinarySignedChannel432)(A:V):
    rawTopNativeTensorPolynomial432 T (fun q:S=>rawTopOrdinarySignedPotential432 N cut center h A q.1 q.2)=
      rawTopNativeTensorPolynomial432 (rawTopNativeSignedTensorPullback432 N T cut center h) (fun q:S=>A q.1 q.2):=by
  classical
  let E:=rawTopNativeSignedStoredSlotEquiv432 N cut center h
  let D:(Fin k→S)≃(Fin k→S):=Equiv.piCongrRight (fun _=>E)
  have hread(r:S):rawTopOrdinarySignedPotential432 N cut center h A r.1 r.2=
      (if h.2 r.1.2 then 1 else -1:ℝ)*A (E r).1 (E r).2:=by
    change _=(if h.2 r.1.2 then 1 else -1:ℝ)*
      A (rawTopNativeSignedStoredSlot432 N cut center h r).1 (rawTopNativeSignedStoredSlot432 N cut center h r).2
    unfold rawTopOrdinarySignedPotential432 rawTopNativeSignedStoredSlot432
    split <;> simp_all
  unfold rawTopNativeTensorPolynomial432
  apply Finset.sum_congr rfl
  intro x _
  exact Fintype.sum_equiv D _ _ (fun r=>by
    simp_rw [hread]
    unfold rawTopNativeSignedTensorPullback432
    have he:(fun j=>E.symm ((D r) j))=r:=by
      funext j
      exact E.symm_apply_apply _
    change T x r * (∏j:Fin k,(if h.2 (r j).1.2 then 1 else -1:ℝ)*A (E (r j)).1 (E (r j)).2)=_
    rw [Finset.prod_mul_distrib]
    change T x r * _ = (T x (fun j=>E.symm ((D r) j))*
      ∏j:Fin k,(if h.2 (E.symm ((D r) j)).1.2 then 1 else -1:ℝ))*_
    have hD(j:Fin k):D r j=E (r j):=rfl
    simp only [he,hD,Equiv.symm_apply_apply]
    ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeSignedTensorPolynomial432

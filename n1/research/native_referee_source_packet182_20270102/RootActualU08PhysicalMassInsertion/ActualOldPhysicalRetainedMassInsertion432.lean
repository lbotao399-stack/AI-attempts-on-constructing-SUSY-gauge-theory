import ActualOldRetainedMassInsertionSum432
import ActualOldRetainedPairMassJet432

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Equiv Equiv.Perm
open scoped Matrix BigOperators

theorem actual_ordered_two_mass_fourInsertion_even432 (N:ℕ)(hN:Even N)(hpos:4≤N)
    (A B:OMat N)(f g:Fin N→ℂ):
    HasDerivAt (fun t:ℂ=>orderedWord N 2 (A+t • B) ![f,g])
      ((1/2:ℂ)*∑i:Fin N,∑j:Fin N,B i j*orderedWord N 4 A ![f,g,massBasis432 i,massBasis432 j]) 0:=by
  obtain ⟨k,hk⟩:=hN
  let r:=k-2
  have he:N=(r+2)*2:=by dsimp [r];omega
  cases he
  exact actual_ordered_two_mass_fourInsertion432 r A B f g

variable {n:ℕ}[NeZero n]

def actualOldRawMicroscopicInsertions432 (U:Config n)(f g:Slot n→ℂ):ℂ :=
  (1/2:ℂ)*∑i:Fin (slotCount n),∑j:Fin (slotCount n),
    orderedMatrix ((charge:Op n)*(1-overlap U)) i j *
      orderedWord (slotCount n) 4 (orderedMatrix ((charge:Op n)*overlap U))
        ![(fun k=>g ((slotOrder n).symm k)),(fun k=>f ((slotOrder n).symm k)),massBasis432 i,massBasis432 j]

theorem actualOldRawPhysicalMassInsertion432 (U:Config n)(f g:Slot n→ℂ):
    HasDerivAt (actualOldRawRetainedPairMass432 U f g)
      (actualOldRawMicroscopicInsertions432 U f g) 0:=by
  have hpos:4≤slotCount n := by
    rw [slotCount_eq]; have hn:0<n:=Nat.pos_of_ne_zero (NeZero.ne n)
    have h4:0<n^4:=pow_pos hn _
    omega
  have heven:Even (slotCount n) := by
    rw [slotCount_eq]
    exact ⟨6*n^4,by omega⟩
  unfold actualOldRawRetainedPairMass432 actualOldRawMicroscopicInsertions432
  have hrows:(fun j i=>(![g,f]:Fin 2→Slot n→ℂ) j ((slotOrder n).symm i))=
      ![(fun k=>g ((slotOrder n).symm k)),(fun k=>f ((slotOrder n).symm k))] :=by
    funext j i
    fin_cases j <;> rfl
  rw [hrows]
  exact actual_ordered_two_mass_fourInsertion_even432 (slotCount n) heven hpos
    (orderedMatrix ((charge:Op n)*overlap U)) (orderedMatrix ((charge:Op n)*(1-overlap U)))
    (fun k=>g ((slotOrder n).symm k)) (fun k=>f ((slotOrder n).symm k))

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_ordered_two_mass_fourInsertion_even432
#print axioms B7ActualOldOriginalObsGauge.actualOldRawPhysicalMassInsertion432

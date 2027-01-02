import Paper.Step02
import ActualFirstSignedChannelCardinalityCandidate432
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-! Source candidate replacement for the missing signed physical
stored read alias. Definitions follow the exact existing caller
formulas, including the centered odd raw pivot and actual negative
stored predecessor. Checked only after this isolated leaf exits successfully. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

abbrev ActualFirstSignedChannel432 := FirstSignedChannelCandidate432.Channel

def actualFirstIdentityChannel432 : ActualFirstSignedChannel432 :=
  (Equiv.refl _,fun _=>true)

def actualFirstInverseChannel432(h:ActualFirstSignedChannel432):
    ActualFirstSignedChannel432:=(h.1.symm,fun j=>h.2 (h.1.symm j))

theorem actualFirstSignedChannelCard432 : Fintype.card ActualFirstSignedChannel432=384 := by
  exact FirstSignedChannelCandidate432.channelCardinality

theorem actualFirstSignedChannelWeightSumCore432 :
    (∑ _h:ActualFirstSignedChannel432,(1/384:ℝ))=1 := by
  exact FirstSignedChannelCandidate432.channelWeightSum

variable {K:ℕ+}

def actualFirstSignedSite432(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):Paper.Lattice K:=
  fun j=>if h.2 (h.1.symm j) then x (h.1.symm j) else -x (h.1.symm j)

def actualFirstSignedSiteInv432(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):Paper.Lattice K:=
  fun i=>if h.2 i then x (h.1 i) else -x (h.1 i)

theorem actualFirstSignedSiteInv_left432(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):
    actualFirstSignedSiteInv432 h (actualFirstSignedSite432 h x)=x:=by
  funext i
  by_cases hi:h.2 i <;> simp [actualFirstSignedSiteInv432,actualFirstSignedSite432,hi]

theorem actualFirstSignedSiteInv_right432(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):
    actualFirstSignedSite432 h (actualFirstSignedSiteInv432 h x)=x:=by
  funext j
  by_cases hj:h.2 (h.1.symm j) <;> simp [actualFirstSignedSiteInv432,actualFirstSignedSite432,hj]

theorem actualFirstSignedSiteInverseChannel432(h:ActualFirstSignedChannel432)(x:Paper.Lattice K):
    actualFirstSignedSite432 (actualFirstInverseChannel432 h) x=actualFirstSignedSiteInv432 h x:=by
  funext i
  simp [actualFirstSignedSite432,actualFirstSignedSiteInv432,actualFirstInverseChannel432]

theorem actualFirstSignedSiteAdd432(h:ActualFirstSignedChannel432)(x y:Paper.Lattice K):
    actualFirstSignedSite432 h (x+y)=actualFirstSignedSite432 h x+actualFirstSignedSite432 h y:=by
  funext j
  by_cases hj:h.2 (h.1.symm j) <;> simp [actualFirstSignedSite432,hj,add_comm]

theorem actualFirstSignedSiteStep432(h:ActualFirstSignedChannel432)(i:Fin 4):
    actualFirstSignedSite432 h (Paper.unitStep (N:=K) i)=
      if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i):=by
  funext j
  by_cases hj:j=h.1 i
  · subst j
    by_cases hi:h.2 i <;> simp [actualFirstSignedSite432,Paper.unitStep,hi]
  · have hi:h.1.symm j≠i:=by
      intro he
      apply hj
      rw [←he,Equiv.apply_symm_apply]
    by_cases hs:h.2 i <;> by_cases ht:h.2 (h.1.symm j) <;>
      simp [actualFirstSignedSite432,Paper.unitStep,hi,hj,Ne.symm hi,Ne.symm hj,hs,ht]

theorem actualFirstInverseChannelInv432(h:ActualFirstSignedChannel432):
    actualFirstInverseChannel432 (actualFirstInverseChannel432 h)=h:=by
  apply Prod.ext
  · simp [actualFirstInverseChannel432]
  · funext i; simp [actualFirstInverseChannel432]

def actualFirstSignedCenteredStoredCore432(h:ActualFirstSignedChannel432)
    (center:Paper.Lattice K)(e:Paper.Lattice K×Fin 4):Paper.Lattice K×Fin 4:=
  let y:=center+actualFirstSignedSite432 h (e.1-center)
  (if h.2 e.2 then y else y-Paper.unitStep (h.1 e.2),h.1 e.2)

/-- The inverse is another signed positive stored map at the same
center. Reflected predecessor is NOT omitted. -/
theorem actualFirstSignedCenteredStoredInvLeft432(h:ActualFirstSignedChannel432)
    (center:Paper.Lattice K)(e:Paper.Lattice K×Fin 4):
    actualFirstSignedCenteredStoredCore432 (actualFirstInverseChannel432 h) center
      (actualFirstSignedCenteredStoredCore432 h center e)=e:=by
  rcases e with ⟨x,i⟩
  apply Prod.ext
  · funext j
    by_cases hi:h.2 i <;> by_cases hj:j=i <;> by_cases hsj:h.2 j
    all_goals
      simp [actualFirstSignedCenteredStoredCore432,actualFirstInverseChannel432,
        actualFirstSignedSite432,Paper.unitStep,hi,hj,hsj,h.1.injective.eq_iff,Pi.add_apply,
        Pi.sub_apply,Pi.neg_apply,eq_comm]
      <;> abel
  · simp [actualFirstSignedCenteredStoredCore432,actualFirstInverseChannel432]

def actualFirstSignedCenteredStoredEquiv432(h:ActualFirstSignedChannel432)
    (center:Paper.Lattice K):Equiv.Perm (Paper.Lattice K×Fin 4) where
  toFun:=actualFirstSignedCenteredStoredCore432 h center
  invFun:=actualFirstSignedCenteredStoredCore432 (actualFirstInverseChannel432 h) center
  left_inv:=actualFirstSignedCenteredStoredInvLeft432 h center
  right_inv:=by
    intro e
    simpa [actualFirstInverseChannelInv432] using
      actualFirstSignedCenteredStoredInvLeft432 (actualFirstInverseChannel432 h) center e

/-- Exact definition from Paper.Functional.fineSite, not a distinct
hard map. This isolated leaf imports compiled Paper.Step02; once
Paper.Functional is built the equality is by reflexivity. -/
def actualFirstFineSiteCore432 {N:ℕ+}(x:Paper.Lattice N):Paper.Lattice (N*2):=
  fun i=>((2*(x i).val+1:ℕ):ZMod (N*2:ℕ+).val)

variable (N:ℕ+)

def actualFirstSignedMidSiteAt432(h:ActualFirstSignedChannel432)(center x:Paper.Lattice N):
    Paper.Lattice N:=
  center+actualFirstSignedSite432 h (x-center)

def actualFirstSignedFineSiteAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (x:Paper.Lattice (N*2)):Paper.Lattice (N*2):=
  actualFirstFineSiteCore432 center+actualFirstSignedSite432 h (x-actualFirstFineSiteCore432 center)

def actualFirstSignedMidStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice N×Fin 4):Paper.Lattice N×Fin 4:=
  let y:=actualFirstSignedMidSiteAt432 N h center e.1
  (if h.2 e.2 then y else y-Paper.unitStep (h.1 e.2),h.1 e.2)

def actualFirstSignedFineStoredAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (e:Paper.Lattice (N*2)×Fin 4):Paper.Lattice (N*2)×Fin 4:=
  let y:=actualFirstSignedFineSiteAt432 N h center e.1
  (if h.2 e.2 then y else y-Paper.unitStep (h.1 e.2),h.1 e.2)

theorem actualFirstSignedFineStoredEquivRead432(h:ActualFirstSignedChannel432)
    (center:Paper.Lattice N)(e:Paper.Lattice (N*2)×Fin 4):
    actualFirstSignedCenteredStoredEquiv432 h (actualFirstFineSiteCore432 center) e=
      actualFirstSignedFineStoredAt432 N h center e:=rfl

theorem actualFirstSignedMidStoredEquivRead432(h:ActualFirstSignedChannel432)
    (center:Paper.Lattice N)(e:Paper.Lattice N×Fin 4):
    actualFirstSignedCenteredStoredEquiv432 h center e=
      actualFirstSignedMidStoredAt432 N h center e:=rfl

def actualFirstSignedMidPullFieldAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField N):Paper.GaugeField N:=
  fun e=>if h.2 e.2 then U (actualFirstSignedMidStoredAt432 N h center e)
    else (U (actualFirstSignedMidStoredAt432 N h center e))⁻¹

def actualFirstSignedFinePullFieldAt432(h:ActualFirstSignedChannel432)(center:Paper.Lattice N)
    (U:Paper.GaugeField (N*2)):Paper.GaugeField (N*2):=
  fun e=>if h.2 e.2 then U (actualFirstSignedFineStoredAt432 N h center e)
    else (U (actualFirstSignedFineStoredAt432 N h center e))⁻¹

def actualFirstSignedRouteStep432(h:ActualFirstSignedChannel432):
    Fin 4⊕Fin 4→Fin 4⊕Fin 4
  | .inl i=>if h.2 i then .inl (h.1 i) else .inr (h.1 i)
  | .inr i=>if h.2 i then .inr (h.1 i) else .inl (h.1 i)

end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedCenteredStoredInvLeft432
#print axioms Step17Source.Occupied.HardTwo.actualFirstSignedFineStoredEquivRead432

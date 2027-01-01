import Step05ActualMIDChangedRegionH500Owner432
import Mathlib.Tactic

/-! Actual fixed possible stencils of Repair §3. The original fixed
finite test list and its exact selected seed incidence remain input.
No arbitrary halo filling, no counting repeated labels as independent. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {N:ℕ+}

theorem actualOriginalDeclaredStencilCard432 {Test:Type*}
    (T:Finset Test)(stencil:Test→Finset (ActualMidStoredLink432 N))(K:ℕ)
    (hSize:∀t∈T,(stencil t).card≤K):
    (actualOriginalMIDDeclaredStencilUnion432 T stencil).card≤K*T.card:=by
  classical
  unfold actualOriginalMIDDeclaredStencilUnion432
  calc
    _≤∑t∈T,(stencil t).card:=Finset.card_biUnion_le
    _≤∑_t∈T,K:=Finset.sum_le_sum hSize
    _=K*T.card:=by rw [Finset.sum_const,nsmul_eq_mul];ring

/-- Retain literal selected test-to-seed map and fixed multiplicity at
one actual owner. No global seed absence assumption. -/
theorem actualOriginalSelectedTestCount432 {Test Seed:Type*}[DecidableEq Seed]
    (T:Finset Test)(S:Finset Seed)(owner:Test→Seed)(J:ℕ)
    (hOwner:∀t∈T,owner t∈S)
    (hCount:∀s∈S,(T.filter fun t=>owner t=s).card≤J):
    T.card≤J*S.card:=by
  classical
  have hunion:S.biUnion (fun s=>T.filter fun t=>owner t=s)=T:=by
    ext t
    constructor
    · intro h
      obtain ⟨s,hs,ht⟩:=Finset.mem_biUnion.mp h
      exact (Finset.mem_filter.mp ht).1
    · intro ht
      exact Finset.mem_biUnion.mpr ⟨owner t,hOwner t ht,Finset.mem_filter.mpr ⟨ht,rfl⟩⟩
  calc
    T.card=(S.biUnion (fun s=>T.filter fun t=>owner t=s)).card:=by rw [hunion]
    _≤∑s∈S,(T.filter fun t=>owner t=s).card:=Finset.card_biUnion_le
    _≤∑_s∈S,J:=Finset.sum_le_sum hCount
    _=J*S.card:=by rw [Finset.sum_const,nsmul_eq_mul];ring

theorem actualOriginalFixedStencilConductanceCard432 {Test Seed:Type*}[DecidableEq Seed]
    (T:Finset Test)(S:Finset Seed)(owner:Test→Seed)
    (stencil:Test→Finset (ActualMidStoredLink432 N))(K J:ℕ)
    (hSize:∀t∈T,(stencil t).card≤K)
    (hOwner:∀t∈T,owner t∈S)
    (hCount:∀s∈S,(T.filter fun t=>owner t=s).card≤J)
    (X:Paper.GaugeField N)(UfineStar:Paper.GaugeField (N*2))
    {k:ℕ}
    (order:(actualMidChangedRegionGraph432
      (actualOriginalMIDDeclaredStencilUnion432 T stencil)).ConnectedComponent≃Fin k):
    ∑r:Fin k,actualSelectedRegionConductance432 X UfineStar
        (actualOriginalMIDDeclaredStencilUnion432 T stencil) order r ≤
      2*(K:ℝ)*(J:ℝ)*(S.card:ℝ):=by
  apply (actualSelectedRegionConductanceTotalLe432 X UfineStar _ order).trans
  have hcard: (actualOriginalMIDDeclaredStencilUnion432 T stencil).card≤K*J*S.card:=
    (actualOriginalDeclaredStencilCard432 T stencil K hSize).trans
      ((Nat.mul_le_mul_left K (actualOriginalSelectedTestCount432 T S owner J hOwner hCount)).trans_eq
      (by ring))
  have hcard' : ((actualOriginalMIDDeclaredStencilUnion432 T stencil).card:ℝ)≤
      (K:ℝ)*(J:ℝ)*(S.card:ℝ):=by exact_mod_cast hcard
  calc
    _≤2*((K:ℝ)*(J:ℝ)*(S.card:ℝ)):=mul_le_mul_of_nonneg_left hcard' (by norm_num)
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalFixedStencilConductanceCard432

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import YM.Extra.WILSON_STARTUP.Funds
import ActualOldRootedFaceScalarAggregation432
namespace Paper
open YM YM.RG YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators YM.WilsonStartup.Start
noncomputable section
set_option maxHeartbeats 600000
variable {n:Side}
abbrev ActualNativeStartupForce432(n:Side):=
  {x:ActualOldRootedFaceScalarAggregation.Hub (X:=Site n)×Support n//x.2.Nonempty∧x.2⊆x.1.val.2}
/-- Literal native Force addresses are a Foot with a distinguished point
of its actual support. Root weights can be equally split over every
support point, so the extra physical root address costs exactly one. -/
def actualPaperNativeForceFoot432(n:Side):ActualNativeStartupForce432 n≃
    Σp:Start.Foot n,{x:Site n//x∈p.val.1} where
  toFun i:=⟨⟨(i.val.1.val.2,i.val.2),i.property⟩,⟨i.val.1.val.1,i.val.1.property⟩⟩
  invFun j:=⟨(⟨(j.2.val,j.1.val.1),j.2.property⟩,j.1.val.2),j.1.property⟩
  left_inv i:=by rcases i with ⟨⟨⟨⟨x,D⟩,hx⟩,I⟩,h⟩;rfl
  right_inv i:=by rcases i with ⟨⟨⟨D,I⟩,h⟩,⟨x,hx⟩⟩;rfl
def actualPaperNativeForcePay432(b:BudgetPoint)(σ:ℝ)(i:ActualNativeStartupForce432 n):ℝ:=
    Start.offer b σ (actualPaperNativeForceFoot432 n i).1 / (i.val.1.val.2).card
/-- Actual old local K budget including all physical rooted labels, with
exact cancellation of the extra root count. -/
theorem actualPaperNativeForceRootBudget432(b:BudgetPoint)(σ a γ:ℝ)
    (h:Start.PacketCost b σ a γ)(ha:a=b.supportExponent)(o:Site n):
    (∑i:ActualNativeStartupForce432 n,if o∈i.val.1.val.2 then b.mass i.val.1.val.2 (actualPaperNativeForcePay432 b σ i) else 0)≤Real.exp γ-1:=by
  let f:Start.Foot n→ℝ:=fun p=>if o∈p.val.1 then Start.offer b σ p*Real.exp (a*coverNumber b.B p.val.1) else 0
  have he:(∑i:ActualNativeStartupForce432 n,if o∈i.val.1.val.2 then b.mass i.val.1.val.2 (actualPaperNativeForcePay432 b σ i) else 0)=∑p:Start.Foot n,f p:=by
    rw [←Equiv.sum_comp (actualPaperNativeForceFoot432 n).symm,Fintype.sum_sigma]
    apply Finset.sum_congr rfl;intro p _
    change (∑x:{x:Site n//x∈p.val.1},if o∈p.val.1 then b.mass p.val.1 (Start.offer b σ p/(p.val.1).card) else 0)=f p
    have hp:p.val.1.Nonempty:=p.property.1.mono p.property.2
    have hc:((p.val.1).card:ℝ)≠0:=by exact_mod_cast (Finset.card_pos.mpr hp).ne'
    by_cases ho:o∈p.val.1
    · unfold f
      rw [if_pos ho]
      simp only [ho,if_true,BudgetPoint.mass,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,ha]
      field_simp <;> ring
    · simp [ho,f]
  rw [he]
  have H:=h.hit (n:=n) o
  let g:ℕ→ℝ:=fun i=>if o∈Start.extent n i then Start.cash n b σ i*Real.exp (a*coverNumber b.B (Start.extent n i)) else 0
  have hg:∀i,g i=if Padded.fixed (Start.Foot n) i then f (Padded.name (Start.Foot n) i) else 0:=by
    intro i;unfold g Start.cash f
    split_ifs <;> simp_all
  rw [←Padded.totals hg]
  exact H.2.2
end
end Paper
#print axioms Paper.actualPaperNativeForceRootBudget432

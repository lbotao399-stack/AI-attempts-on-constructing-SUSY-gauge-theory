import XuGap.ActualStationaryFreeGramScale948
import XuGap.ActualStationaryCountableMarkedProduct948

/-! Actual Cartesian cover exponential summation: all signed integers
on each of the four genuine cell displacement axes, no finite-period
count. -/
noncomputable section
namespace XuGap.ActualStationaryFreeGramEnvelope948
open scoped BigOperators
open XuGap.ActualStationaryCountableMarkedProduct948

def env (q:ℝ) (z:ℤ):ℝ:=q^z.natAbs

theorem env_sum (q:ℝ) (hq:0≤q) (h1:q<1):
    Summable (env q) ∧ (∑' z:ℤ,env q z)=(1+q)/(1-q) := by
  let e:=Equiv.intEquivNatSumNat.symm
  let f:ℕ⊕ℕ→ℝ:=env q ∘ e
  have hL:Summable (f ∘ Sum.inl):=by
    simpa [f,e,env,Function.comp_def,Equiv.intEquivNatSumNat] using summable_geometric_of_lt_one hq h1
  have hR:Summable (f ∘ Sum.inr):=by
    simpa [f,e,env,Function.comp_def,Equiv.intEquivNatSumNat,pow_succ',mul_comm] using
      (summable_geometric_of_lt_one hq h1).mul_left q
  have hS:Summable f:=Summable.sum f hL hR
  have he:(∑' x:ℕ⊕ℕ,f x)=∑' z:ℤ,env q z:=e.tsum_eq (env q)
  refine ⟨e.summable_iff.mp hS,?_⟩
  have hLV:(∑' i:ℕ,f (Sum.inl i))=(1-q)⁻¹:=by
    simpa [f,e,env,Function.comp_def,Equiv.intEquivNatSumNat] using tsum_geometric_of_lt_one hq h1
  have hRV:(∑' i:ℕ,f (Sum.inr i))=q*(1-q)⁻¹:=by
    have hh:(∑' i:ℕ,q*q^i)=q*(1-q)⁻¹:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hq h1]
    simpa [f,e,env,Function.comp_def,Equiv.intEquivNatSumNat,pow_succ'] using hh
  rw [←he,Summable.tsum_sum hL hR,hLV,hRV]
  field_simp


abbrev Cover:=ℤ×(ℤ×(ℤ×ℤ))

def env4 (q:ℝ) (z:Cover):ℝ:=env q z.1*(env q z.2.1*(env q z.2.2.1*env q z.2.2.2))

theorem env4_sum (q:ℝ) (hq:0≤q) (h1:q<1):
    Summable (env4 q) ∧ (∑' z:Cover,env4 q z)=((1+q)/(1-q))^4 := by
  obtain ⟨hE,hv⟩:=env_sum q hq h1
  have hP:∀x:ℤ,0≤env q x:=fun x=>pow_nonneg hq _
  obtain ⟨h2,hv2⟩:=positive_product_sum (env q) (env q) hP hP hE hE
  obtain ⟨h3,hv3⟩:=positive_product_sum (env q) (fun p:ℤ×ℤ=>env q p.1*env q p.2) hP
    (fun z=>mul_nonneg (hP _) (hP _)) hE h2
  obtain ⟨h4,hv4⟩:=positive_product_sum (env q) (fun p:ℤ×(ℤ×ℤ)=>env q p.1*(env q p.2.1*env q p.2.2)) hP
    (fun z=>mul_nonneg (hP _) (mul_nonneg (hP _) (hP _))) hE h3
  refine ⟨h4,?_⟩
  unfold env4
  rw [hv4,hv3,hv2,hv]
  ring

theorem actual_cover_bound (b L:ℝ) (hb:0<b) (hL:1≤L):
    Summable (env4 (Real.exp (-(b/L^2)))) ∧
    (∑' z:Cover,env4 (Real.exp (-(b/L^2))) z)≤(2*(1+b)/b)^4*L^8 := by
  have hLp:0<L:=by linarith
  obtain ⟨hS,h⟩:=env4_sum (Real.exp (-(b/L^2))) (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hb (pow_pos hLp 2))))
  exact ⟨hS,h.le.trans (ActualStationaryFreeGramScale948.four_dimensional_bound b L hb hL)⟩

end XuGap.ActualStationaryFreeGramEnvelope948
end
#print axioms XuGap.ActualStationaryFreeGramEnvelope948.env_sum
#print axioms XuGap.ActualStationaryFreeGramEnvelope948.env4_sum
#print axioms XuGap.ActualStationaryFreeGramEnvelope948.actual_cover_bound

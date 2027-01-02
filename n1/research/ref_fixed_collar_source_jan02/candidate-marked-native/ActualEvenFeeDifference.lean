import ActualEvenLogDifference
set_option autoImplicit false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree
open Vow EvenSource Push.AbsoluteSums Trees Ursell Push.AbsoluteSums.Graph Bake Gas Wray Larch Nor
open scoped BigOperators Classical
variable {n:Side}{P:BudgetPoint}{h a d gamma s:ℝ}{F G:Pax n}
namespace FeeBook
variable (Q:FeeBook P.B gamma d)(hh:1≤h)(ha:0≤a)(hs:0<s)(hs1:s≤1)
lemma comparisonEven
    (pH:MonoEvenQ P h (a+d) G (gamma/2))
    (pD:MonoEvenQ P h (a+d) (F-G) (s*gamma/10)):
    MonoEvenQ P h a (FeeD P F-FeeD P G) (s*ticket_f P.B gamma d):=by
  obtain ⟨A,hA,pA⟩:=pH; obtain ⟨B,hB,pB⟩:=pD
  let T:Aura n→ℝ:=fun i=>(5/3)*(A i+B i/s)
  have Aa i:0≤A i:=(hA i).wage (zero_le_one.trans hh)
  have Bb i:0≤B i:=(hB i).wage (zero_le_one.trans hh)
  have tt i:0≤T i:=by unfold T; positivity
  have he i:(3/5:ℝ)*T i=A i+B i/s:=by unfold T; ring
  have hG:∀ i,EvenMedal P i.val ∅ (G i) h ((3/5)*T i):=
    fun i=>(hA i).big (by rw [he]; exact le_add_of_nonneg_right (div_nonneg (Bb i) hs.le))
  have hF:∀ i,EvenMedal P i.val ∅ (F i) h ((3/5)*T i):=by
    intro i
    have H:EvenMedal P i.val ∅ ((F-G) i + G i) h (B i+A i):=(hB i).plus (hA i)
    rw [Pi.sub_apply,sub_add_cancel] at H
    refine H.big ?_
    rw [he]
    have k:B i ≤ B i / s:=(le_div_iff₀ hs).2 (mul_le_of_le_one_right (Bb i) hs1)
    linarith
  have hD:∀ i,EvenMedal P i.val ∅ (F i-G i) h (s*(3/5)*T i):=by
    intro i; apply (hB i).big
    rw [mul_assoc,he,mul_add,mul_div_cancel₀ _ hs.ne']; exact le_add_of_nonneg_left (mul_nonneg hs.le (Aa i))
  have budget i:tallB T P.B (a+d) i≤gamma:=by
    unfold T tallB
    simp only [Pi.add_apply,mul_add,mul_assoc,mul_comm _ (5/3:ℝ),←mul_sum,←sum_add_distrib]
    -- Same original support sum, fixed source-independent root currency:
    have e:(∑ j∈Finset.univ.filter (fun j:Aura n=>i∈j.val),
        (5/3)*(A j+B j/s)*currency P.B (a+d) j.val)
        =(5/3)*(tallB A P.B (a+d) i+tallB B P.B (a+d) i/s):=by
      unfold tallB; rw [mul_sum]; simp_rw [add_mul,sum_add_distrib,div_mul_eq_mul_div,Finset.sum_div]
    rw [e]
    have qB:tallB B P.B (a+d) i/s≤gamma/10:=by
      apply (div_le_iff₀ hs).2
      exact (pB i).trans_eq (by ring)
    nlinarith [pA i,qB,Q.coal]
  let ready:= Sour.ready_T Q.coal Q.beats Q.rate tt budget
  refine ⟨fun i=>s*spanD i T 0,fun i=>?_,fun i=>?_⟩
  · exact spinDifferenceEven hh hs.le hF hG hD ready ha 0
  · -- The rooted sum is the original thinX with one overall scalar.
    have H:=thinX ready ha i 0
    have E:tallB (fun j=>s*spanD j T 0) P.B a i
      =s*tallB (fun j=>spanD j T 0) P.B a i:=by
      unfold tallB; simp_rw [mul_assoc,mul_sum]
    rw [E,ticket_f]
    simpa only [pow_zero,mul_one] using mul_le_mul_of_nonneg_left H hs.le
end FeeBook
end YM.CF.Py.Rate

import ActualStationaryLaurentDivisionAbsolute432
import Mathlib.Analysis.Normed.Group.InfiniteSum

noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators

/-- Actual equal-output exponent grouping fiber; each original
partial Laurent occurrence belongs to exactly one such fiber. -/
def actualStationaryLaurentDivFiber432 {k:ℕ}(q:Fin k×Fin 4)
    (m:ActualStationaryLaurentExponent432 k):
    Set (ActualStationaryLaurentDivisionKey432 k q):=
  {p|actualStationaryLaurentDivExponent432 q p=m}

theorem actualStationaryLaurentDivCoeffFiber432 {k:ℕ}(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (m:ActualStationaryLaurentExponent432 k):
    actualStationaryLaurentDivCoeff432 q C m=
      ∑' p:actualStationaryLaurentDivFiber432 q m,
        actualStationaryLaurentDivValue432 q C p.val:=by
  classical
  unfold actualStationaryLaurentDivCoeff432
  rw [tsum_subtype]
  congr 1
  funext p
  by_cases h:actualStationaryLaurentDivExponent432 q p=m <;>
    simp [actualStationaryLaurentDivFiber432,Set.indicator,h]

/-- Actual source absolute weighted pre-sum feeds the signed
grouped Laurent coefficient without multiplying by output labels.
The graph is partitioned by its genuine output exponent, so
every source occurrence is spent once. -/
theorem actualStationaryLaurentDivGroupedSummable432 {k:ℕ}
    (η η':ℝ)(hη':0≤η')(hη:η'<η)(q:Fin k×Fin 4)
    (C:ActualStationaryLaurentExponent432 k→ℝ)
    (hC:Summable (actualStationaryLaurentWeightedAbs432 η C)):
    Summable (actualStationaryLaurentWeightedAbs432 η'
      (actualStationaryLaurentDivCoeff432 q C)):=by
  let f:=actualStationaryLaurentDivWeightedMass432 η' q C
  have hf:Summable f:=actualStationaryLaurentDivSummable432 η η' hη' hη q C hC
  have hf0:0≤f:=by
    intro p
    dsimp [f,actualStationaryLaurentDivWeightedMass432]
    positivity
  have huniq:∀p:ActualStationaryLaurentDivisionKey432 k q,
      ∃! m:ActualStationaryLaurentExponent432 k,p∈actualStationaryLaurentDivFiber432 q m:=by
    intro p
    exact ⟨actualStationaryLaurentDivExponent432 q p,rfl,fun m hm=>hm.symm⟩
  have hs:=((summable_partition hf0 huniq).mp hf).2
  have hv:Summable (fun p=>|actualStationaryLaurentDivValue432 q C p|):=
    Summable.of_nonneg_of_le (fun _=>abs_nonneg _) (fun p=>by
      dsimp [f,actualStationaryLaurentDivWeightedMass432]
      nlinarith [Real.one_le_exp_iff.mpr
        (mul_nonneg hη' (by positivity:0≤(actualStationaryLaurentLength432
          (actualStationaryLaurentDivExponent432 q p):ℝ))),
        abs_nonneg (actualStationaryLaurentDivValue432 q C p)]) hf
  apply Summable.of_nonneg_of_le
    (f:=fun m=>∑' p:actualStationaryLaurentDivFiber432 q m,f p.val)
  · intro m
    unfold actualStationaryLaurentWeightedAbs432
    positivity
  · intro m
    let Fib:=actualStationaryLaurentDivFiber432 q m
    have hsub:Summable (fun p:Fib=>|actualStationaryLaurentDivValue432 q C p.val|):=
      hv.subtype _
    have hn:|∑' p:Fib,actualStationaryLaurentDivValue432 q C p.val|≤
        ∑' p:Fib,|actualStationaryLaurentDivValue432 q C p.val|:=by
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f:=fun p:Fib=>actualStationaryLaurentDivValue432 q C p.val)
          (by simpa only [Real.norm_eq_abs] using hsub))
    unfold actualStationaryLaurentWeightedAbs432
    rw [actualStationaryLaurentDivCoeffFiber432]
    calc
      _≤(∑' p:Fib,|actualStationaryLaurentDivValue432 q C p.val|)*
          Real.exp (η'*(actualStationaryLaurentLength432 m:ℝ)):=
        mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
      _=∑' p:Fib,f p.val:=by
        rw [←tsum_mul_right]
        congr 1
        funext p
        dsimp [f,actualStationaryLaurentDivWeightedMass432]
        rw [show actualStationaryLaurentDivExponent432 q p.val=m from p.property]
  · exact hs

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStationaryLaurentDivGroupedSummable432

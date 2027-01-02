import ActualOldNativeRatioOrderedQuadraticExponent432
import ActualOldNativeRatioNeumannConvergence432
/-! Exact endpoint-wise limit of all original ordered quadratic ratio
labels. The actual same full covariance precision is recovered, not
a second independent Gaussian. True weighted smallness is the
separate physical source of the displayed row reserve. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851 Filter
open scoped Matrix BigOperators Topology
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Nonempty G][Fintype I][DecidableEq I]
theorem actualOldNativeRatioOrderedQuadraticLimit432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i j':I):
    Tendsto (fun n:ℕ=>∑k∈Finset.range n,∑x:G,∑p:Fin k→G,
      ratioExponent A O j β g loc z (.quadratic i j' x (List.ofFn p))) atTop
      (𝓝 (β*(g:ℂ)^2/2*
        (((actualSymCovariance A O)⁻¹-A) (loc i) (loc j'):ℂ)*(z i:ℂ)*(z j':ℂ))) :=by
  let C:=actualSymCovariance A O
  let E:=A*C-1
  have hr:=actualOldNativeRatioNeumannPointwise432 A C hC δ B hδ hδ1 hB hE hA (loc i) (loc j')
  have hc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hlim:=((hc.const_mul (β*(g:ℂ)^2/2)).mul_const (z i:ℂ)).mul_const (z j':ℂ)
  apply hlim.congr
  intro n
  simp_rw [actualOldNativeRatioOrderedQuadraticDegree432]
  simp_rw [←Finset.sum_mul,←Finset.mul_sum]
  simp only [Function.comp_apply]
  rw [Finset.sum_mul]
  simp only [Matrix.sum_apply,Complex.ofReal_sum,C,E]
theorem actualOldNativeRatioOrderedQuadraticTsum432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i j':I):
    let f:=fun k:ℕ=>∑x:G,∑p:Fin k→G,ratioExponent A O j β g loc z (.quadratic i j' x (List.ofFn p))
    Summable f ∧ (∑'k,f k)=β*(g:ℂ)^2/2*
        (((actualSymCovariance A O)⁻¹-A) (loc i) (loc j'):ℂ)*(z i:ℂ)*(z j':ℂ):=by
  intro f
  let E:=A*actualSymCovariance A O-1
  let K:=‖β*(g:ℂ)^2/2*(z i:ℂ)*(z j':ℂ)‖*B
  have hEn:rowCap (-E) δ:=by
    intro i
    simpa only [Matrix.neg_apply,abs_neg] using hE i
  have hentry(k:ℕ):|(((-E)^(k+1))*A) (loc i) (loc j')|≤δ^(k+1)*B:=by
    have h:=actualAbsRowMul ((-E)^(k+1)) A (δ^(k+1)) B (pow_nonneg hδ _) hB
      (actualOldNativeRatioPowerRowCap432 (-E) δ hδ hEn (k+1)) hA
    exact (Finset.single_le_sum (f:=fun x:G=>|(((-E)^(k+1))*A) (loc i) x|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ (loc j'))).trans (h (loc i))
  have hbound(k:ℕ):‖f k‖≤K*δ^(k+1):=by
    dsimp only [f]
    rw [actualOldNativeRatioOrderedQuadraticDegree432]
    change ‖β*(g:ℂ)^2/2*(((-E)^(k+1)*A) (loc i) (loc j'):ℂ)*(z i:ℂ)*(z j':ℂ)‖≤_
    rw [show β*(g:ℂ)^2/2*(((-E)^(k+1)*A) (loc i) (loc j'):ℂ)*(z i:ℂ)*(z j':ℂ)=
      (β*(g:ℂ)^2/2*(z i:ℂ)*(z j':ℂ))*(((-E)^(k+1)*A) (loc i) (loc j'):ℂ) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _≤‖β*(g:ℂ)^2/2*(z i:ℂ)*(z j':ℂ)‖*(δ^(k+1)*B):=mul_le_mul_of_nonneg_left (hentry k) (norm_nonneg _)
      _=_:=by unfold K;ring
  have hgeom:Summable (fun k:ℕ=>K*δ^(k+1)):=by
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
      (summable_geometric_of_lt_one hδ hδ1).mul_left (K*δ)
  have hs:Summable f:=Summable.of_norm_bounded hgeom hbound
  exact ⟨hs,tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
    (actualOldNativeRatioOrderedQuadraticLimit432 A O hC δ B hδ hδ1 hB hE hA j β g loc z i j')⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedQuadraticLimit432

#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedQuadraticTsum432

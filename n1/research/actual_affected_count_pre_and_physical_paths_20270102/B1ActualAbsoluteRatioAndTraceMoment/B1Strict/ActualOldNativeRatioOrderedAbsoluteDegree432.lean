import ActualOldNativeRatioOrderedExponentLimit432
/-! Absolute value of EACH original ordered label, before summing
any signs. True repeated intermediate roster and the same E=AC−I.
This closes fixed-volume absolute degree convergence, not a volume-
uniform component bound or Gaussian moment. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualRowColQuadratic851
open scoped Matrix BigOperators
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Fintype I][DecidableEq I]
def actualOldNativeRatioAbsMatrix432(A:Matrix G G ℝ):Matrix G G ℝ:=fun i j=>|A i j|
theorem actualOldNativeRatioAbsChain432(A E:Matrix G G ℝ)(i j:G)(l:List G):
    |actualRatioChain A E i j l|=actualOldNativePositiveRatioChain432 (actualOldNativeRatioAbsMatrix432 A) (actualOldNativeRatioAbsMatrix432 E) i j l:=by
  induction l generalizing i with
  | nil=>rfl
  | cons x xs ih=>
    rw [actualRatioChain,abs_mul,abs_neg,ih,actualOldNativePositiveRatioChain432]
    rfl

theorem actualOldNativeRatioOrderedAbsChainDegree432(A E:Matrix G G ℝ)(n:ℕ)(i j:G):
    (∑x:G,∑p:Fin n→G,|actualRatioChain A E i j (x::List.ofFn p)|)=
      (((actualOldNativeRatioAbsMatrix432 E)^(n+1))*actualOldNativeRatioAbsMatrix432 A) i j:=by
  have h:=actualOldNativeRatioPositiveOrderedSum432 (actualOldNativeRatioAbsMatrix432 A) (actualOldNativeRatioAbsMatrix432 E) (n+1) i j
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _:Fin (n+1)=>G)),Fintype.sum_prod_type] at h
  simp_rw [List.ofFn_succ] at h
  change (∑x:G,∑p:Fin n→G,actualOldNativePositiveRatioChain432 (actualOldNativeRatioAbsMatrix432 A)
    (actualOldNativeRatioAbsMatrix432 E) i j (x::List.ofFn p))=_ at h
  simpa only [actualOldNativeRatioAbsChain432] using h

theorem actualOldNativeRatioAbsMatrixRowCap432(A:Matrix G G ℝ)(a:ℝ)(h:rowCap A a):rowCap (actualOldNativeRatioAbsMatrix432 A) a:=by
  intro i
  simpa only [actualOldNativeRatioAbsMatrix432,abs_abs] using h i

theorem actualOldNativeRatioOrderedAbsExponentDegree432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (δ B:ℝ)(hδ:0≤δ)(hB:0≤B)(hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i k:I)(n:ℕ):
    (∑x:G,∑p:Fin n→G,‖ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))‖)≤
      ‖β*(g:ℂ)^2/2*(z i:ℂ)*(z k:ℂ)‖*B*δ^(n+1):=by
  let E:=A*actualSymCovariance A O-1
  let AA:=actualOldNativeRatioAbsMatrix432 A
  let EE:=actualOldNativeRatioAbsMatrix432 E
  let K:=‖β*(g:ℂ)^2/2*(z i:ℂ)*(z k:ℂ)‖
  have hterm(x:G)(p:Fin n→G):‖ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))‖=
      K*|actualRatioChain A E (loc i) (loc k) (x::List.ofFn p)|:=by
    rw [actualOldNativeRatioQuadraticExact432]
    dsimp only [K,E]
    rw [show β*(g:ℂ)^2/2*(actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::List.ofFn p):ℂ)*(z i:ℂ)*(z k:ℂ)=
      (β*(g:ℂ)^2/2*(z i:ℂ)*(z k:ℂ))*(actualRatioChain A (A*actualSymCovariance A O-1) (loc i) (loc k) (x::List.ofFn p):ℂ) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hrow:=actualAbsRowMul (EE^(n+1)) AA (δ^(n+1)) B (pow_nonneg hδ _) hB
      (actualOldNativeRatioPowerRowCap432 EE δ hδ (actualOldNativeRatioAbsMatrixRowCap432 E δ hE) _) (actualOldNativeRatioAbsMatrixRowCap432 A B hA)
  have he:(EE^(n+1)*AA) (loc i) (loc k)≤δ^(n+1)*B:=
    (le_abs_self _).trans ((Finset.single_le_sum (f:=fun x:G=>|((EE^(n+1))*AA) (loc i) x|)
      (fun _ _=>abs_nonneg _) (Finset.mem_univ (loc k))).trans (hrow (loc i)))
  simp_rw [hterm,←Finset.mul_sum]
  rw [actualOldNativeRatioOrderedAbsChainDegree432]
  exact (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans_eq (by ring)

theorem actualOldNativeRatioOrderedAbsoluteSummable432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)(hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(i k:I):
    Summable (fun n:ℕ=>∑x:G,∑p:Fin n→G,‖ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))‖):=by
  let K:=‖β*(g:ℂ)^2/2*(z i:ℂ)*(z k:ℂ)‖*B
  have hgeom:Summable (fun n:ℕ=>K*δ^(n+1)):=by
    simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using
      (summable_geometric_of_lt_one hδ hδ1).mul_left (K*δ)
  apply Summable.of_nonneg_of_le
  · intro n
    exact Finset.sum_nonneg fun x _=>Finset.sum_nonneg fun p _=>norm_nonneg _
  · intro n
    exact actualOldNativeRatioOrderedAbsExponentDegree432 A O δ B hδ hB hE hA j β g loc z i k n
  · exact hgeom
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedAbsChainDegree432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedAbsExponentDegree432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedAbsoluteSummable432

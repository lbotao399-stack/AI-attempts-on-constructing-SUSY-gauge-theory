import ActualOldNativeRatioFullOrderedExponent432
/-! Exact original finite grouped ordered Mayer product and its limit on
the same actual active Gaussian exponent. The finite roster includes
every true ordered label at each depth (including repeated coordinates).
No claim of absolute all-label product or independent normalized law. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851 XuGap.ActualRowColQuadratic851 Filter
open scoped Matrix BigOperators Topology
noncomputable section
variable {G I:Type}[Fintype G][DecidableEq G][Nonempty G][Fintype I][DecidableEq I]
def actualOldNativeRatioOrderedMayerProduct432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(N:ℕ):ℂ:=
    (∏i:I,(1+(Complex.exp (ratioExponent A O j β g loc z (.linear i))-1)))*
      ∏n∈Finset.range N,∏i:I,∏k:I,∏x:G,∏p:Fin n→G,
        (1+(Complex.exp (ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p)))-1))

theorem actualOldNativeRatioOrderedMayerProductEq432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(loc:I↪G)(z:I→ℝ)(N:ℕ):
    actualOldNativeRatioOrderedMayerProduct432 A O j β g loc z N=
      Complex.exp ((∑i:I,ratioExponent A O j β g loc z (.linear i))+
        ∑n∈Finset.range N,∑i:I,∑k:I,∑x:G,∑p:Fin n→G,ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))) :=by
  unfold actualOldNativeRatioOrderedMayerProduct432
  have h(a:ℂ):1+(Complex.exp a-1)=Complex.exp a:=by ring
  simp_rw [h,←Complex.exp_sum,←Complex.exp_add]

theorem actualOldNativeRatioOrderedMayerLimit432(A:Matrix G G ℝ)(O:NativeWindowRoster G)
    (hC:(actualSymCovariance A O).PosDef)(δ B:ℝ)(hδ:0≤δ)(hδ1:δ<1)(hB:0≤B)
    (hE:rowCap (A*actualSymCovariance A O-1) δ)(hA:rowCap A B)
    (j:G→ℝ)(β:ℂ)(g:ℝ)(active:Finset G)(e:I≃active)(z:I→ℝ):
    let loc:I↪G:=⟨fun i=>(e i).val,fun i k h=>e.injective (Subtype.ext h)⟩
    let zz:=actualOldNativeActiveZeroExtension432 active e z
    Tendsto (actualOldNativeRatioOrderedMayerProduct432 A O j β g loc z) atTop
      (𝓝 (Complex.exp (-β*(g:ℂ)*((zz⬝ᵥ(A*ᵥactualFullMean A O j+j):ℝ):ℂ)+
        β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance A O)⁻¹-A)*ᵥzz):ℝ):ℂ)))):=by
  intro loc zz
  let Q:=fun n:ℕ=>∑i:I,∑k:I,∑m∈Finset.range n,∑x:G,∑p:Fin m→G,
    ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))
  let q:=∑i:I,∑k:I,∑'m:ℕ,∑x:G,∑p:Fin m→G,
    ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))
  have hQ:Tendsto Q atTop (𝓝 q):=by
    unfold Q q
    apply tendsto_finset_sum
    intro i _
    apply tendsto_finset_sum
    intro k _
    exact (actualOldNativeRatioOrderedQuadraticTsum432 A O hC δ B hδ hδ1 hB hE hA j β g loc z i k).1.hasSum.tendsto_sum_nat
  let lin:=∑i:I,ratioExponent A O j β g loc z (.linear i)
  have hsum:=actualOldNativeRatioFullOrderedExponent432 A O hC δ B hδ hδ1 hB hE hA j β g active e z
  change lin+q=-β*(g:ℂ)*((zz⬝ᵥ(A*ᵥactualFullMean A O j+j):ℝ):ℂ)+
    β*(g:ℂ)^2/2*((zz⬝ᵥ(((actualSymCovariance A O)⁻¹-A)*ᵥzz):ℝ):ℂ) at hsum
  rw [←hsum]
  have hlim:=Complex.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.add hQ : Tendsto (fun n=>lin+Q n) atTop (𝓝 (lin+q)))
  apply hlim.congr
  intro n
  have hh:Q n=(∑m∈Finset.range n,∑i:I,∑k:I,∑x:G,∑p:Fin m→G,
      ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p))):=by
    unfold Q
    calc
      _=∑i:I,∑m∈Finset.range n,∑k:I,∑x:G,∑p:Fin m→G,
          ratioExponent A O j β g loc z (.quadratic i k x (List.ofFn p)):=by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _=_:=Finset.sum_comm
  rw [actualOldNativeRatioOrderedMayerProductEq432]
  change Complex.exp (lin+Q n)=Complex.exp (lin+_)
  rw [hh]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedMayerProductEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioOrderedMayerLimit432

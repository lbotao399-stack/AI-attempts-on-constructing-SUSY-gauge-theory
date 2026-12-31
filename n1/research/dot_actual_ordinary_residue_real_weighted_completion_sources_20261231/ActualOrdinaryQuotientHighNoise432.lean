import ActualOrdinaryQuotientFilterMass432

/-! The actual high-alias contribution to the same physical
soft noise is paid by its actual high derivative energy. The
positive weights are the actual fine Δ, all away from principal. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators

private theorem actualOrdinaryFiniteWeightedCS432 {K:Type}
    (s:Finset K)(F a:K→ℂ)(d:K→ℝ)(hd:∀k∈s,0<d k):
    ‖∑k∈s,F k*a k‖^2≤
      (∑k∈s,‖F k‖^2/d k)*(∑k∈s,d k*‖a k‖^2):=by
  let x:=fun k=>‖F k‖/Real.sqrt (d k)
  let y:=fun k=>Real.sqrt (d k)*‖a k‖
  have hxy:∀k∈s,x k*y k=‖F k*a k‖:=by
    intro k hk
    unfold x y
    rw [norm_mul]
    field_simp [(Real.sqrt_pos.mpr (hd k hk)).ne'] <;> ring
  have hx2:∀k∈s,x k^2=‖F k‖^2/d k:=by
    intro k hk
    unfold x
    rw [div_pow,Real.sq_sqrt (hd k hk).le]
  have hy2:∀k∈s,y k^2=d k*‖a k‖^2:=by
    intro k hk
    unfold y
    rw [mul_pow,Real.sq_sqrt (hd k hk).le]
  have hsum:‖∑k∈s,F k*a k‖≤∑k∈s,x k*y k:=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun k hk=>(hxy k hk).symm)))
  have hCS:(∑k∈s,x k*y k)^2≤(∑k∈s,x k^2)*(∑k∈s,y k^2):=by
    have hN:0≤∑i∈s,∑j∈s,(x i*y j-x j*y i)^2:=
      Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>sq_nonneg _))
    have he:(∑i∈s,∑j∈s,(x i*y j-x j*y i)^2)=
        2*(∑i∈s,x i^2)*(∑j∈s,y j^2)-2*(∑i∈s,x i*y i)^2:=by
      have he' (i j:K):(x i*y j-x j*y i)^2=
          x i^2*y j^2+y i^2*x j^2-2*(x i*y i)*(x j*y j):=by ring
      simp_rw [he',Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
        ←Finset.sum_mul]
      ring
    rw [he] at hN
    linarith
  have hX:(∑k∈s,x k^2)=∑k∈s,‖F k‖^2/d k:=Finset.sum_congr rfl hx2
  have hY:(∑k∈s,y k^2)=∑k∈s,d k*‖a k‖^2:=Finset.sum_congr rfl hy2
  rw [hX,hY] at hCS
  exact (pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hCS

theorem actualOrdinaryQuotientHighNoise432
    (step:ActualOrdinaryHistoryStep)(hOdd:step.L%2=1)(hJ:1≤step.J)
    (p:HistMomentum)(a:HistAlias step.L→Fin 4→ℂ)(i:Fin 4)
    (hr:∀j,(p j).im=0)(hx:∀j,|(p j).re|≤3*Real.pi/2):
    ‖∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
      histFilter step.L step.J (histAliasMomentum step.L p l) i*a l i‖^2≤
      (step.L:ℝ)^4*actualOrdinaryQuotientFilterMassConst432 step.J*
        (∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
          (histDelta (histAliasMomentum step.L p l)).re*‖a l i‖^2):=by
  classical
  let B:=Finset.univ.erase (histPrincipalAlias step.L step.hL)
  let d:=fun l=>(histDelta (histAliasMomentum step.L p l)).re
  let F:=fun l=>histFilter step.L step.J (histAliasMomentum step.L p l) i
  have hd:∀l∈B,0<d l:=by
    intro l hl
    exact (show 0<1/(288*(step.L:ℝ)^2) by positivity).trans_le
      (actualOrdinaryQuotientHighDeltaLower432 step hOdd p hr hx l (Finset.mem_erase.mp hl).1)
  calc
    _≤(∑l∈B,‖F l‖^2/d l)*(∑l∈B,d l*‖a l i‖^2):=
      actualOrdinaryFiniteWeightedCS432 B F (fun l=>a l i) d hd
    _≤_:=mul_le_mul_of_nonneg_right
      (actualOrdinaryQuotientHighFilterMass432 step hOdd hJ p i hr hx)
      (Finset.sum_nonneg (fun l hl=>mul_nonneg (hd l hl).le (sq_nonneg _)))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryQuotientHighNoise432

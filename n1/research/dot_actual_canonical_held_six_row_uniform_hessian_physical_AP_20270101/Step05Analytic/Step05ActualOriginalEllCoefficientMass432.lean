import Step05ActualOriginalEllFinitePlaneSum432

noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {Q Z:Type} [Fintype Q]

theorem rawTopOriginalFinitePlaneCoefficientMass432(c:Q→Z→ℝ)(F:Q→Z→ℕ→ℝ)(r:ℝ)(hr:0≤r)
    (ha:Summable (fun zk:(Q×Z)×ℕ=>‖c zk.1.1 zk.1.2*r^zk.2*F zk.1.1 zk.1.2 zk.2‖)):
    Summable (fun k:ℕ=> ‖∑'z:Z,∑q:Q,c q z*F q z k‖ * r^k):=by
  let g:=fun z:(Q×Z)×ℕ=>‖c z.1.1 z.1.2*r^z.2*F z.1.1 z.1.2 z.2‖
  have hg:Summable g:=ha
  have hmajor:Summable (fun k:ℕ=>∑'p:Q×Z,g (p,k)):=hg.prod_symm.prod
  apply Summable.of_nonneg_of_le (fun _=>mul_nonneg (norm_nonneg _) (pow_nonneg hr _)) _ hmajor
  intro k
  let f:=fun p:Q×Z=>c p.1 p.2*r^k*F p.1 p.2 k
  have hf:Summable (fun p:Q×Z=>‖f p‖):=
    hg.comp_injective (i:=fun p:Q×Z=>(p,k)) (fun _ _ h=>congrArg Prod.fst h)
  have h:=norm_tsum_le_tsum_norm hf
  rw [rawTopOriginalFinitePlaneSeries432 c F r ha k] at h
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hr k)] at h
  simpa [g,f,mul_comm,Real.norm_eq_abs] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalFinitePlaneCoefficientMass432

import XuGap.ActualNativePrincipalFill
namespace XuGap.ActualNativeGraphScalar
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativePrincipalFill

theorem real_graph_lower (v:Fin 4→ℝ):
    1≤‖1+dot (fun i=>(v i:ℂ)) (fun i=>(v i:ℂ))‖:=by
  have h:1+dot (fun i=>(v i:ℂ)) (fun i=>(v i:ℂ)) =
    ((1+∑ i:Fin 4,(v i)^2:ℝ):ℂ):=by
    unfold dot
    push_cast
    simp [pow_two]
  rw [h,Complex.norm_real,Real.norm_eq_abs]
  have hn:0≤∑ i:Fin 4,(v i)^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- Uniform perturbation of the punctured occupied graph's actual
complex bilinear scalar; real positivity persists after a quantitative
component variation, not by formal conjugation. -/
theorem graph_scalar_stable (v:Fin 4→ℂ) (w:Fin 4→ℝ) (C e:ℝ)
    (_hC:0≤C) (he:0≤e) (hv:∀ i,‖v i‖≤C)
    (hw:∀ i,|w i|≤C) (hvw:∀ i,‖v i-(w i:ℂ)‖≤e)
    (hsmall:8*C*e≤1/2):
    1/2≤‖1+dot v v‖:=by
  let wC:Fin 4→ℂ:=fun i=>(w i:ℂ)
  have h : (1+dot v v)-(1+dot wC wC)=∑ i:Fin 4,(v i-wC i)*(v i+wC i):=by
    unfold dot
    simp_rw [show ∀ i:Fin 4,(v i-wC i)*(v i+wC i)=v i*v i-wC i*wC i by intro i;ring]
    rw [Finset.sum_sub_distrib]
    ring
  have hdiff:‖(1+dot v v)-(1+dot wC wC)‖≤8*C*e:=by
    rw [h]
    calc
      _≤∑ i:Fin 4,‖(v i-wC i)*(v i+wC i)‖:=norm_sum_le _ _
      _≤∑ _i:Fin 4,e*(2*C):=Finset.sum_le_sum fun i _=>by
        rw [norm_mul]
        exact mul_le_mul (hvw i) ((norm_add_le _ _).trans (by
          have hwi:‖wC i‖≤C:=by simpa [wC,Real.norm_eq_abs] using hw i
          linarith [hv i])) (norm_nonneg _) he
      _=_:=by simp;ring
  have hh:=norm_add_le ((1+dot wC wC)-(1+dot v v)) (1+dot v v)
  rw [sub_add_cancel,norm_sub_rev] at hh
  have hl:=real_graph_lower w
  linarith

#print axioms XuGap.ActualNativeGraphScalar.real_graph_lower
#print axioms XuGap.ActualNativeGraphScalar.graph_scalar_stable
end
end XuGap.ActualNativeGraphScalar

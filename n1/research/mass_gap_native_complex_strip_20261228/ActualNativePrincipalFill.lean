import Mathlib
namespace XuGap.ActualNativePrincipalFill
noncomputable section
open Complex
open scoped BigOperators

def dot (u v:Fin 4→ℂ):ℂ:=∑ i,u i*v i

def reg (D A B:ℂ) (d u:Fin 4→ℂ):ℂ:=
  D*(1+dot u u)+2*A*dot d u+A^2*B

theorem dot_bound (u v:Fin 4→ℂ) (a b:ℝ) (ha:0≤a) (_hb:0≤b)
    (hu:∀ i,‖u i‖≤a) (hv:∀ i,‖v i‖≤b):
    ‖dot u v‖≤4*a*b:=by
  unfold dot
  calc
    _≤∑ i:Fin 4,‖u i*v i‖:=norm_sum_le _ _
    _≤∑ _i:Fin 4,a*b:=Finset.sum_le_sum fun i _=>by
      rw [norm_mul]
      exact mul_le_mul (hu i) (hv i) (norm_nonneg _) ha
    _=_:=by simp;ring

/-- Literal pole removal uses complex bilinear dot, not conjugate squares.
The numerator is holomorphic in the actual raw sine and alias graphs. -/
theorem reg_rationalize (D A B:ℂ) (d u:Fin 4→ℂ)
    (hD:D≠0) (h:dot d d=D*B):
    reg D A B d u=D*(1+dot (fun i=>u i+A*d i/D) (fun i=>u i+A*d i/D)):=by
  unfold reg dot at *
  have hh (i:Fin 4):
      (u i+A*d i/D)*(u i+A*d i/D)=u i*u i+
        (2*A/D)*(d i*u i)+(A/D)^2*(d i*d i):=by ring
  simp_rw [hh,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [h]
  field_simp [hD]
  ring

/-- Near the true removable origin: only small principal variables
are used; the nonprincipal graph need only be bounded. -/
theorem reg_near_origin (D A B:ℂ) (d u:Fin 4→ℂ) (x C:ℝ)
    (hx:0≤x) (hC:0≤C)
    (hD:‖D‖≤x) (hA:‖A-1‖≤x) (hA0:‖A‖≤2)
    (hB:‖B-2‖≤x) (hd:∀ i,‖d i‖≤x) (hu:∀ i,‖u i‖≤C):
    ‖reg D A B d u-2‖≤x*(11+16*C+4*C^2):=by
  have hh:reg D A B d u-2 =
      D*(1+dot u u)+2*A*dot d u+A^2*(B-2)+2*(A-1)*(A+1):=by
    unfold reg; ring
  rw [hh]
  have h1:‖D*(1+dot u u)‖≤x*(1+4*C*C):=by
    rw [norm_mul]
    apply mul_le_mul hD _ (norm_nonneg _) hx
    calc
      _≤‖(1:ℂ)‖+‖dot u u‖:=norm_add_le _ _
      _≤_:=by rw [norm_one]; linarith [dot_bound u u C C hC hC hu hu]
  have h2:‖2*A*dot d u‖≤16*x*C:=by
    rw [norm_mul,norm_mul]
    norm_num
    have h:=dot_bound d u x C hx hC hd hu
    nlinarith [mul_le_mul (show ‖A‖≤2 from hA0) h (norm_nonneg _) (by norm_num)]
  have h3:‖A^2*(B-2)‖≤4*x:=by
    rw [norm_mul,norm_pow]
    exact mul_le_mul (by nlinarith [norm_nonneg A]) hB (norm_nonneg _) (by positivity)
  have h4:‖2*(A-1)*(A+1)‖≤6*x:=by
    rw [norm_mul,norm_mul]
    norm_num
    have h:‖A+1‖≤3:=by
      have hh:=norm_add_le A (1:ℂ)
      rw [norm_one] at hh
      linarith
    nlinarith [mul_le_mul hA h (norm_nonneg _) hx]
  have h5:=norm_add_le (D*(1+dot u u)+2*A*dot d u+A^2*(B-2)) (2*(A-1)*(A+1))
  have h6:=norm_add_le (D*(1+dot u u)+2*A*dot d u) (A^2*(B-2))
  have h7:=norm_add_le (D*(1+dot u u)) (2*A*dot d u)
  linarith

theorem reg_near_origin_lower (D A B:ℂ) (d u:Fin 4→ℂ) (x C:ℝ)
    (hx:0≤x) (hC:0≤C)
    (hD:‖D‖≤x) (hA:‖A-1‖≤x) (hA0:‖A‖≤2)
    (hB:‖B-2‖≤x) (hd:∀ i,‖d i‖≤x) (hu:∀ i,‖u i‖≤C)
    (hsmall:x*(11+16*C+4*C^2)≤1):
    1≤‖reg D A B d u‖:=by
  have h:‖reg D A B d u-2‖≤1:=(reg_near_origin D A B d u x C hx hC hD hA hA0 hB hd hu).trans hsmall
  have hl:=norm_add_le (2-reg D A B d u) (reg D A B d u)
  rw [sub_add_cancel,norm_sub_rev] at hl
  norm_num at hl
  linarith

#print axioms XuGap.ActualNativePrincipalFill.dot_bound
#print axioms XuGap.ActualNativePrincipalFill.reg_rationalize
#print axioms XuGap.ActualNativePrincipalFill.reg_near_origin
#print axioms XuGap.ActualNativePrincipalFill.reg_near_origin_lower
end
end XuGap.ActualNativePrincipalFill

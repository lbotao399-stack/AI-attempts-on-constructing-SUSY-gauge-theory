import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Finite algebra in R178. No assertion of formalized Haar,
   spectral estimates, fieldwise curvature bounds, or D06 closure. -/
namespace D06CovariantHodge178

section Operators
variable {R : Type*} [Ring R]

theorem ordered_path_ratios (A B Bi C Ci D : R)
    (hB : Bi*B=1) (hC : Ci*C=1) :
    (A*Bi)*(B*Ci)*(C*D)=A*D := by
  calc
    _ = A*(Bi*B)*(Ci*C)*D := by noncomm_ring
    _ = _ := by simp [hB,hC]

theorem triple_quadratic_defect (A B C : R) :
    (1+A)*(1+B)*(1+C)-(1+A+B+C) =
      A*B + A*C + B*C + A*B*C := by noncomm_ring

theorem hodge_pair_expansion (E I A B : R) (c : R)
    (h : I*E=c-E*I) :
    E*I*(A*B)+I*E*(B*A) = c*(B*A)+E*I*(A*B-B*A) := by
  rw [h]
  noncomm_ring

theorem square_hop (T Ti : R) (hh : Ti*T=1) (ht : T*Ti=1) :
    (T-1)*(1-Ti) = -((Ti-1)*(T-1)) := by
  calc
    _ = T-(T*Ti)-1+Ti := by noncomm_ring
    _ = T-1-1+Ti := by rw [ht]
    _ = -((Ti*T)-Ti-T+1) := by rw [hh]; noncomm_ring
    _ = _ := by noncomm_ring

theorem second_derivative_order (T Ti B : R) (h : T*Ti=1) :
    (T+Ti-(1+1))*B = (T-1)*(B-Ti*B) := by
  calc
    _ = T*B - (1:R)*B-B+Ti*B := by noncomm_ring
    _ = T*B - (T*Ti)*B-B+Ti*B := by rw [h]
    _ = _ := by noncomm_ring

theorem two_hop_cross (X Xi Y : R) :
    Y*Xi*X = Xi*X*Y+Xi*(Y*X-X*Y)+(Y*Xi-Xi*Y)*X := by
  noncomm_ring

theorem regulated_split (L Rv Delta Mass B Df W : R)
    (hR : Rv*(Delta+Mass)=1) (hB : Delta*B=Df+W) :
    L*B = L*Rv*Df+L*Rv*W+L*Rv*Mass*B := by
  symm
  calc
    _ = L*Rv*(Df+W+Mass*B) := by noncomm_ring
    _ = L*(Rv*(Delta+Mass))*B := by rw [←hB]; noncomm_ring
    _ = L*B := by rw [hR,mul_one]

theorem differentiated_inverse (R₀ A dA dR : R)
    (h : R₀*A=1) (hd : dA*R₀+A*dR=0) :
    dR = -(R₀*dA*R₀) := by
  have h' : R₀*(dA*R₀+A*dR)=0 := by rw [hd,mul_zero]
  have h'' : R₀*dA*R₀+dR=0 := by
    calc
      _ = R₀*dA*R₀+(R₀*A)*dR := by rw [h,one_mul]
      _ = _ := by
        calc
          _ = R₀*(dA*R₀+A*dR) := by noncomm_ring
          _ = _ := h'
  exact eq_neg_of_add_eq_zero_right h''

end Operators

theorem killing_tangent (t c : ℚ) : t*c-c*t=0 := by ring

theorem radial_vector_square (q2 n2 qn t : ℚ)
    (hq : q2=1) (hn : n2=1) (h : qn=t) :
    n2+t^2*q2-2*t*qn=1-t^2 := by rw [hq,hn,h]; ring

theorem radial_weight_cap (χ t C τ : ℚ)
    (hχ : 0≤χ) (hC : 0≤C) (hτ : 0≤τ)
    (h₀ : χ≤C)
    (h₁ : χ*τ*(1+t)≤C) :
    τ*χ^2*(1-t^2)≤2*C^2 := by
  have hb : 1-t^2≤2*(1+t) := by nlinarith [sq_nonneg (t+1)]
  calc
    _ ≤ (τ*χ^2) * (2*(1+t)) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2*χ*(χ*τ*(1+t)) := by ring
    _ ≤ 2*χ*C := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ 2*C*C := mul_le_mul_of_nonneg_right (by linarith) hC
    _ = _ := by ring

#print axioms ordered_path_ratios
#print axioms triple_quadratic_defect
#print axioms hodge_pair_expansion
#print axioms square_hop
#print axioms second_derivative_order
#print axioms two_hop_cross
#print axioms regulated_split
#print axioms differentiated_inverse
#print axioms killing_tangent
#print axioms radial_vector_square
#print axioms radial_weight_cap
end D06CovariantHodge178

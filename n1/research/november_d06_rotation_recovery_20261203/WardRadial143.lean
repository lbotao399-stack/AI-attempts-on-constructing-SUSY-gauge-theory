import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D06.R143WardRadial

/-- At a single oriented face the three link derivatives are half its quaternion vector
(up to signs and an orthogonal change of frame). -/
theorem face_casimir (c u v w : ℝ) (h : c^2+u^2+v^2+w^2=1) :
    (u/2)^2+(v/2)^2+(w/2)^2=(1-c^2)/4 := by linarith

theorem electric_diagonal (β c v2 : ℝ) (_hβ : β≠0) (h : v2=1-c^2) :
    (β/2)^2*v2/(8*β)-3*c/16=β*(1-c^2)/32-3*c/16 := by
  subst v2
  field_simp [_hβ]
  ring

theorem magnetic_diagonal (β c v2 : ℝ) (h : v2=1-c^2) :
    -β/8*(v2/4) = -β*(1-c^2)/32 := by subst v2; ring

/-- Product rule on the native skew-Haar link frame. -/
theorem radial_adjoint (c b a a' lap grad2 : ℝ)
    (hl : lap= -3*c/4) (hg : grad2=(1-c^2)/4) :
    -(a*lap+a'*grad2+b*a*grad2) = (3*c*a-(1-c^2)*(a'+b*a))/4 := by
  subst lap; subst grad2; ring

/-- Log derivative of the integrating factor exp(bc)(1-c²)^(3/2). -/
theorem radial_flux_ode (c b w wp a ap d : ℝ) (hc : 1-c^2≠0) (hw : w≠0)
    (hlog : wp=(b-3*c/(1-c^2))*w)
    (hflux : wp*a+w*ap= -4*d*w/(1-c^2)) :
    (3*c*a-(1-c^2)*(ap+b*a))/4=d := by
  rw [hlog] at hflux
  field_simp [hc,hw] at hflux
  linarith only [hflux]

theorem complement_score (div ref rest : ℝ) :
    (-div-ref-rest)+rest = -div-ref := by ring

/-- Covariance of Y−d*X at both ends, given disjointness for all three cross terms. -/
theorem separated_replacement (yy dy yd dd : ℝ)
    (h1 : dy=0) (h2 : yd=0) (h3 : dd=0) : yy-dy-yd+dd=yy := by
  rw [h1,h2,h3]; ring

theorem two_physical_coefficients (β c : ℝ) :
    (β*(1-c^2)/32-3*c/16 = -3*c/32-(3*c-β*(1-c^2))/32) ∧
    (-β*(1-c^2)/32 = -3*c/32+(3*c-β*(1-c^2))/32) := by
  constructor <;> ring

theorem mixed_face_cancellation (b ap aq : ℝ) :
    b*((-1/8-3*ap/32)+(1/8-3*aq/32))/2 = -3*b*(ap+aq)/64 := by ring

/-- Finite two-arc predecessor bound after compact temporal endpoint smearing:
x=q^(l/2), u and v are the two arc exponentials times D. -/
theorem two_arc_predecessor (x u v : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hu : u ≤ x) (hv : v ≤ x) :
    (1-x^2)^2*(u+v) ≤ 8*(1-x)^2*x := by
  have h₁ : u+v ≤ 2*x := by linarith
  have h₂ : (1+x)^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (show 0 ≤ 3+x by linarith)]
  calc
    _ ≤ (1-x^2)^2*(2*x) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = (2*x*(1-x)^2)*(1+x)^2 := by ring
    _ ≤ (2*x*(1-x)^2)*4 := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by ring

#print axioms two_arc_predecessor
#print axioms two_physical_coefficients
#print axioms mixed_face_cancellation
#print axioms face_casimir
#print axioms electric_diagonal
#print axioms magnetic_diagonal
#print axioms radial_adjoint
#print axioms radial_flux_ode
#print axioms complement_score
#print axioms separated_replacement
end D06.R143WardRadial

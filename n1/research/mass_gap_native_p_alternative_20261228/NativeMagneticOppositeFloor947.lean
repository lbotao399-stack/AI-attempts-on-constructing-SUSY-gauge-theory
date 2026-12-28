import Mathlib
namespace XuGap.NativeMagneticOppositeFloor947
noncomputable section

/-- Positive lower bound from two measurements of the same output:
the unperturbed complement floor and the projection of the first
perturbation onto the charged ground. No full graph inverse. -/
theorem two_block_floor (g c B eps lam x y t:ℝ)
    (_hg:0<g) (_hc:0<c) (_hB:0≤B) (heps:0<eps) (hlam:0<lam)
    (hx:0≤x) (hy:0≤y)
    (h1:g*y≤t+eps*B*(x+y))
    (h2:eps*c*x≤t+eps*B*y)
    (hsmall1:lam*B≤c/2)
    (hsmall2:eps*B*(lam+1)≤lam*g/2)
    (hsmall3:eps*c≤lam*g) :
    (eps*c/2)/(lam+1)*(x+y)≤t := by
  have ha:=mul_le_mul_of_nonneg_left h1 hlam.le
  have hb:=mul_le_mul_of_nonneg_right hsmall1 (mul_nonneg heps.le hx)
  have hcc:=mul_le_mul_of_nonneg_right hsmall2 hy
  have hdd:=mul_le_mul_of_nonneg_right hsmall3 hy
  have hh:(eps*c/2)*(x+y)≤(lam+1)*t:=by nlinarith only [ha,h2,hb,hcc,hdd]
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (show 0<lam+1 by positivity)).mpr (by linarith only [hh])

/-- All smallness conditions are satisfiable for fixed actual
positive unperturbed gap g and first block floor c. -/
theorem choose_perturb_smallness (g c B:ℝ) (hg:0<g) (hc:0<c) (hB:0≤B):
    ∃ lam eps:ℝ,0<lam ∧ 0<eps ∧ eps≤1 ∧
      lam*B≤c/2 ∧ eps*B*(lam+1)≤lam*g/2 ∧ eps*c≤lam*g := by
  let lam:=c/(2*(B+1))
  have hl:0<lam:=by unfold lam; positivity
  let eps:=min 1 (min (lam*g/(2*(B+1)*(lam+1))) (lam*g/c))
  have he:0<eps:=by unfold eps; exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨lam,eps,hl,he,min_le_left _ _,?_,?_,?_⟩
  · unfold lam
    have hh : 0<2*(B+1):=by positivity
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hh).mpr
    nlinarith [hc.le]
  · have h:eps≤lam*g/(2*(B+1)*(lam+1)):=(min_le_right _ _).trans (min_le_left _ _)
    have ht:= (le_div_iff₀ (show 0<2*(B+1)*(lam+1) by positivity)).mp h
    nlinarith [mul_nonneg (mul_nonneg he.le (by positivity : 0≤lam+1)) (show 0≤(1:ℝ) by norm_num)]
  · have h:eps≤lam*g/c:=(min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀ hc).mp h

section Vectors
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Opposite-chirality coercivity once the exact unperturbed
zero-mode/complement split and the actual two charged row reader
are inserted. d is D0 applied to the complement, v0,v1 are the
same perturbation on the low and high pieces, P is contractive. -/
theorem projected_perturbation_floor (d v0 v1:E) (P:E→L[ℝ]F)
    (g c B eps lam x y:ℝ) (hg:0<g) (hc:0<c) (hB:0≤B) (heps:0<eps) (hlam:0<lam)
    (hx:0≤x) (hy:0≤y) (hd:g*y≤‖d‖)
    (hV0:‖v0‖≤B*x) (hV1:‖v1‖≤B*y)
    (hP:‖P‖≤1) (hPd:P d=0) (hPV0:c*x≤‖P v0‖)
    (hsmall1:lam*B≤c/2) (hsmall2:eps*B*(lam+1)≤lam*g/2) (hsmall3:eps*c≤lam*g):
    (eps*c/2)/(lam+1)*(x+y)≤‖d+eps•(v0+v1)‖ := by
  let z:=d+eps•(v0+v1)
  have hz:d=z-eps•(v0+v1):=by unfold z; abel
  have h1:g*y≤‖z‖+eps*B*(x+y):=by
    calc
      _≤‖d‖:=hd
      _≤‖z‖+‖eps•(v0+v1)‖:=by rw [hz]; exact norm_sub_le _ _
      _≤_:=by
        rw [norm_smul,Real.norm_of_nonneg heps.le]
        have h:‖v0+v1‖≤B*(x+y):=(norm_add_le _ _).trans (by linarith only [hV0,hV1])
        linarith [mul_le_mul_of_nonneg_left h heps.le]
  have hP1:‖P v1‖≤B*y:=((P.le_of_opNorm_le hP v1).trans_eq (one_mul _)).trans hV1
  have hPz:‖P z‖≤‖z‖:= (P.le_of_opNorm_le hP z).trans_eq (one_mul _)
  have hproj:P z=eps•(P v0+P v1):=by simp [z,hPd,map_add,map_smul]
  have hp : eps•P v0=P z-eps•P v1:=by rw [hproj,smul_add]; abel
  have h2:eps*c*x≤‖z‖+eps*B*y:=by
    calc
      _≤eps*‖P v0‖:=by linarith [mul_le_mul_of_nonneg_left hPV0 heps.le]
      _=‖eps•P v0‖:=by rw [norm_smul,Real.norm_of_nonneg heps.le]
      _≤‖P z‖+‖eps•P v1‖:=by rw [hp]; exact norm_sub_le _ _
      _≤_:=by rw [norm_smul,Real.norm_of_nonneg heps.le]; linarith [mul_le_mul_of_nonneg_left hP1 heps.le,hPz]
  exact two_block_floor g c B eps lam x y ‖z‖ hg hc hB heps hlam hx hy h1 h2 hsmall1 hsmall2 hsmall3

end Vectors
end
end XuGap.NativeMagneticOppositeFloor947
#print axioms XuGap.NativeMagneticOppositeFloor947.two_block_floor
#print axioms XuGap.NativeMagneticOppositeFloor947.choose_perturb_smallness
#print axioms XuGap.NativeMagneticOppositeFloor947.projected_perturbation_floor

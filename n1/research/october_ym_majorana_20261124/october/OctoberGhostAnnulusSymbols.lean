-- SPDX-License-Identifier: Apache-2.0
import OctoberBareGhostBubble

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open Function Finset Filter YM YM.Lattice YM.RG YM.Exterior YM.Precision YM.Wilson YM.Bloch YM.Laurent
  YM.Stationary YM.Stationary.Audience Matrix
open scoped BigOperators Topology

theorem stone_cos (k : Track) :
    stone (axes k) = ((∑ j : Axis, (2-2*Real.cos (k j)):ℝ):ℂ) := by
  unfold stone dotProduct
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  change (Complex.exp (Complex.I * -(↑(k j))) - 1) * (Complex.exp (Complex.I * ↑(k j))-1) = _
  rw [Complex.cos,mul_comm Complex.I (-(k j:ℂ)),mul_comm Complex.I (k j:ℂ)]
  have paired : Complex.exp (-(k j:ℂ)*Complex.I)*Complex.exp ((k j:ℂ)*Complex.I)=1 := by
    rw [← Complex.exp_add,show -(k j:ℂ)*Complex.I+(k j:ℂ)*Complex.I=0 by ring, Complex.exp_zero]
  linear_combination paired

theorem stone_shift (k : Track) (t : ℝ) :
    stone (axes (k+t • step (0:Axis))) =
      stone (axes k) + ((2*(Real.cos (k 0)-Real.cos (k 0+t)):ℝ):ℂ) := by
  rw [stone_cos,stone_cos,← Complex.ofReal_add]
  congr 1
  simp [Fin.sum_univ_succ,step]
  ring

theorem shadeK_rectangle (k : Track) (hk : FrontBox k) :
    flay k ^2/16 ≤ (shadeK (axes k))^2 ∧ (shadeK (axes k))^2 ≤ flay k^2 := by
  have h := orbit_lower k hk
  have r := orbit_nonneg k
  constructor
  · nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (1/4:ℝ)*flay k) h 2]
  · have sym := (stone_real (axes_real k)).symm.trans (stone_cos k)
    have price : (shadeK (axes k))^2 = ∑ j : Axis, (2-2*Real.cos (k j)) := by exact_mod_cast sym
    rw [price,orbit_sqr]
    refine sum_le_sum fun j _ => ?_
    have angle : 2*(k j/2)=k j := by ring
    have cos2 := Real.cos_two_mul (k j/2)
    rw [angle] at cos2
    have bound := Real.sin_sq_le_sq (x:=k j/2)
    nlinarith only [bound,cos2,Real.sin_sq_add_cos_sq (k j/2)]

/-- The value and first two scalar-argument derivatives of the one-insertion multiplier,
    evaluated at equal incoming and outgoing momenta in the source's normalization. -/
theorem ninth_vertex_derivatives (s μ : ℝ) (hs : 0 < s+μ^2) :
    let x := (s+μ^2)⁻¹
    let f := fun q : ℝ =>
      let y := (q+μ^2)⁻¹
      1-μ^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)
    f s=1-9*μ^20*x^10 ∧ deriv f s=45*μ^20*x^11 ∧
      iteratedDeriv 2 f s= -330*μ^20*x^12 := by
  intro x f
  let F (y : ℝ) := 1-μ^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)
  let P (y : ℝ) := -μ^20*(x^9 + 2*x^8*y + 3*x^7*y^2 + 4*x^6*y^3 +
      5*x^5*y^4 + 6*x^4*y^5 + 7*x^3*y^6 + 8*x^2*y^7 + 9*x*y^8)
  let Q (y : ℝ) := -μ^20*(2*x^8 + 6*x^7*y + 12*x^6*y^2 + 20*x^5*y^3 +
      30*x^4*y^4 + 42*x^3*y^5 + 56*x^2*y^6 + 72*x*y^7)
  have dF (y : ℝ) : HasDerivAt F (P y) y := by
    have h : DifferentiableAt ℝ F y := by dsimp [F]; fun_prop
    apply h.hasDerivAt.congr_deriv
    dsimp only [F,P]
    simp (disch := fun_prop) [deriv_fun_sub,deriv_fun_mul,deriv_fun_add,deriv_fun_pow]
    ring
  have dP (y : ℝ) : HasDerivAt P (Q y) y := by
    have h : DifferentiableAt ℝ P y := by dsimp [P]; fun_prop
    apply h.hasDerivAt.congr_deriv
    dsimp only [P,Q]
    simp (disch := fun_prop) [deriv_fun_mul,deriv_fun_add,deriv_fun_pow]
    left
    ring
  let g (z : ℝ) := (z+μ^2)⁻¹
  have dg (z : ℝ) (hn : z+μ^2≠0) : HasDerivAt g (-(g z)^2) z := by
    apply (((hasDerivAt_id z).add_const (μ^2)).inv hn).congr_deriv
    simp [g,inv_pow,div_eq_mul_inv]
  have deriv_at (z : ℝ) (hn : z+μ^2≠0) : HasDerivAt f (P (g z)*(-(g z)^2)) z :=
    (dF (g z)).comp z (dg z hn)
  have P_at : P x = -45*μ^20*x^9 := by dsimp only [P]; ring
  have Q_at : Q x = -240*μ^20*x^8 := by dsimp only [Q]; ring
  have one : deriv f s = P x*(-x^2) := (deriv_at s hs.ne').deriv
  have two := ((dP x).comp s (dg s hs.ne')).mul (((dg s hs.ne').pow 2).neg)
  have loc : deriv f =ᶠ[nhds s] fun z => P (g z)*(-(g z)^2) := by
    filter_upwards [((continuous_id.add continuous_const).continuousAt (x:=s)).eventually_ne hs.ne'] with z hz
    exact (deriv_at z hz).deriv
  refine ⟨?_, ?_, ?_⟩
  · change F x=_
    dsimp only [F]
    ring
  · rw [one,P_at]
    ring
  · rw [iteratedDeriv_succ,iteratedDeriv_one,loc.deriv_eq]
    change deriv ((P ∘ g)*(-(g^2))) s = _
    rw [two.deriv]
    change Q x * (-x^2) * (-x^2) + P x * (-((2:ℕ)*x^(2-1)*(-x^2))) = _
    rw [P_at,Q_at]
    ring

/-- The exact regulated one-vertex multiplier and both derivatives have a uniform
    twentieth-power regulator remainder on the real Brillouin annulus. -/
theorem ninth_vertex_annulus (k : Track) (box : FrontBox k) {μ : ℝ} (hm : 0 < μ)
    (annulus : μ ≤ flay k) :
    let r := flay k
    let s := (shadeK (axes k))^2
    let x := (s+μ^2)⁻¹
    let f := fun q : ℝ =>
      let y := (q+μ^2)⁻¹
      1-μ^20*x*y*(x^2+x*y+y^2)*(x^6+x^3*y^3+y^6)
    |f s-1| ≤ 9*16^10*(μ/r)^20 ∧
    r^2*|deriv f s| ≤ 45*16^11*(μ/r)^20 ∧
    r^4*|iteratedDeriv 2 f s| ≤ 330*16^12*(μ/r)^20 := by
  intro r s x f
  have hr : 0 < r := hm.trans_le annulus
  have hs : 0 < s+μ^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hm)
  have earlier : r^2/16 ≤ s := (shadeK_rectangle k box).1
  have hx : x ≤ 16/r^2 := by
    change (s+μ^2)⁻¹ ≤ 16/r^2
    rw [inv_le_comm₀ hs (by positivity)]
    rw [inv_div]
    linarith [sq_nonneg μ]
  have x0 : 0 ≤ x := (inv_pos.mpr hs).le
  obtain ⟨hv,hd,hd2⟩ := ninth_vertex_derivatives s μ hs
  change f s=_ at hv
  change deriv f s=_ at hd
  change iteratedDeriv 2 f s=_ at hd2
  change f s=1-9*μ^20*x^10 at hv
  change deriv f s=45*μ^20*x^11 at hd
  change iteratedDeriv 2 f s= -330*μ^20*x^12 at hd2
  rw [hv,hd,hd2]
  rw [show 1-9*μ^20*x^10-1= -(9*μ^20*x^10) by ring,
    show -330*μ^20*x^12= -(330*μ^20*x^12) by ring,abs_neg,abs_neg]
  rw [abs_of_nonneg (by positivity : 0 ≤ 9*μ^20*x^10),
    abs_of_nonneg (by positivity : 0 ≤ 45*μ^20*x^11),
    abs_of_nonneg (by positivity : 0 ≤ 330*μ^20*x^12)]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ 9*μ^20*(16/r^2)^10 := by gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ r^2*(45*μ^20*(16/r^2)^11) := by gcongr
      _ = _ := by field_simp
  · calc
      _ ≤ r^4*(330*μ^20*(16/r^2)^12) := by gcongr
      _ = _ := by field_simp

end OctoberRecovery.Stationary

#print axioms OctoberRecovery.Stationary.stone_shift
#print axioms OctoberRecovery.Stationary.shadeK_rectangle
#print axioms OctoberRecovery.Stationary.ninth_vertex_derivatives
#print axioms OctoberRecovery.Stationary.ninth_vertex_annulus

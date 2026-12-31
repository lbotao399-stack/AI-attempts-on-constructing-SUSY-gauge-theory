import SlopeSelection.Barrier

/-! The cost on the bottom interval is controlled by the two vertical
sides and the top. No boundary value of a limiting function is used. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open scoped Complex
open Complex (I)

def panel (l r h : ℝ) := Icc l r ×ℂ Icc 0 h

variable {l r h a b p : ℝ}

theorem excess_holo {s : Set ℂ} {U V : ℂ → ℂ}
    (ha : DifferentiableOn ℂ U s) (hb : DifferentiableOn ℂ V s)
    (hu : ∀ z ∈ s, 1 ≤ (U z).re) (hv : ∀ z ∈ s, 1 ≤ (V z).re) (p : ℝ) :
    DifferentiableOn ℂ (fun z => excess p (U z) (V z)) s := by
  have u : ∀ z ∈ s, U z ∈ Complex.slitPlane := fun z hz =>
    Complex.mem_slitPlane_iff.mpr (.inl (by linarith [hu z hz]))
  have v : ∀ z ∈ s, V z ∈ Complex.slitPlane := fun z hz =>
    Complex.mem_slitPlane_iff.mpr (.inl (by linarith [hv z hz]))
  have f : DifferentiableOn ℂ (fun z => flow (U z) (V z)) s :=
    (differentiableOn_const _).mul (ha.sub hb)
  have d : DifferentiableOn ℂ (fun z => damp p (U z) (V z)) s :=
    (ha.cpow_const u).mul (hb.cpow_const v)
  exact (((((differentiableOn_const _).sub d).add (f.mul d)).add
    ((differentiableOn_const _).mul (ha.add hb))).add ((differentiableOn_const _).mul
      ((ha.cpow_const u).add (hb.cpow_const v)))).sub f

theorem pt_mem {x y : ℝ} (hx : x ∈ Icc l r) (hy : y ∈ Icc 0 h) :
    (x : ℂ) + (y : ℂ) * I ∈ panel l r h := by
  simpa [panel, Complex.mem_reProdIm] using And.intro hx hy

theorem bottom_mem {x : ℝ} (hx : x ∈ Icc l r) (hh : 0 < h) :
    (x : ℂ) ∈ panel l r h := by
  simpa using pt_mem hx (left_mem_Icc.mpr hh.le)

theorem three_sides {E : ℂ → ℂ} (hh : 0 < h)
    (hl : l ≤ a) (hab : a ≤ b) (hr : b ≤ r) (he : DifferentiableOn ℂ E (panel l r h)) :
    ‖∫ x : ℝ in a..b, E x‖ ≤ ‖∫ x : ℝ in a..b, E (x + (h : ℂ)*I)‖ +
        ‖∫ y : ℝ in (0 : ℝ)..h, E (b + (y : ℂ)*I)‖ + ‖∫ y : ℝ in (0 : ℝ)..h, E (a + (y : ℂ)*I)‖ := by
  have hh' : DifferentiableOn ℂ E (Icc a b ×ℂ Icc 0 h) := by
    exact he.mono (fun _ hz => ⟨Icc_subset_Icc hl hr hz.1, hz.2⟩)
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    E (a : ℂ) (b + (h : ℂ)*I) (by simpa [uIcc_of_le hab, uIcc_of_le hh.le] using hh')
  simp [smul_eq_mul] at rect
  have aux (x y u v : ℂ) (e : x - y + I*u - I*v = 0) :
      ‖x‖ ≤ ‖y‖ + ‖u‖ + ‖v‖ := by
    rw [show x = y - I*u + I*v by linear_combination e]
    refine (norm_add_le _ _).trans ?_
    have k := norm_sub_le y (I*u)
    simpa [norm_mul] using add_le_add k (le_refl ‖I*v‖)
  exact aux _ _ _ _ rect

def side (h : ℝ) := |∫ y in (0 : ℝ)..h, y ^ (-1/2 : ℝ)|

theorem vertical {E : ℂ → ℂ} (hh : 0 < h) (hp : 0 < p) (x G : ℝ)
    (hv : ∀ y ∈ Ioc 0 h, ‖E (x + (y : ℂ)*I)‖ ≤ 20*p*(G*y^(-1/4 : ℝ))^2) :
    ‖∫ y : ℝ in (0 : ℝ)..h, E (x + (y : ℂ)*I)‖ ≤ 20*p*G^2*side h := by
  have i : IntervalIntegrable (fun y : ℝ => y ^ (-1/2 : ℝ)) volume 0 h :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine (intervalIntegral.norm_integral_le_of_norm_le ?_ (i.const_mul (20*p*G^2))).trans ?_
  · rw [uIoc_of_le hh.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    refine (hv y hy).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_mul_natCast hy.1.le, show (-1/4 : ℝ) * ↑(2 : ℕ) = -1/2 by norm_num]
    ring
  · rw [intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 20*p*G^2)]
    exact le_rfl

end SlopeSelection

#print axioms SlopeSelection.excess_holo
#print axioms SlopeSelection.pt_mem
#print axioms SlopeSelection.bottom_mem
#print axioms SlopeSelection.three_sides
#print axioms SlopeSelection.vertical

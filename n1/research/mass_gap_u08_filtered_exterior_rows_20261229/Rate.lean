import ExteriorRead.Event

/-! Dimension and period constants are fixed before an onset is
selected. The scale comparison is explicit at each stage. -/
namespace ExteriorRead

theorem wave_price {a β R A B u : ℝ} (ha : 0 < a) (hb : 0 ≤ β)
    (hA : 0 ≤ A) (hw : R^2 ≤ A*a*u) (hc : u*β ≤ B) :
    R^2*β/a ≤ A*B := by
  rw [div_le_iff₀ ha]
  apply (mul_le_mul_of_nonneg_right hw hb).trans
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hA ha.le)
  linarith

theorem wave_single {a β R t d M p X z : ℝ}
    (hd : 0 ≤ d) (hp : 0 ≤ p)
    (hx : X ≤ M*t) (hs : t^2 = R^2*(2*d*β/a))
    (hw : R^2*β/a ≤ z) (hz : M^2*(2*d)*z ≤ p^2) :
    X ≤ p := by
  apply hx.trans
  apply le_of_sq_le_sq _ hp
  rw [mul_pow, hs]
  have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ M^2*(2*d) by positivity)
  apply le_trans _ hz
  convert h using 1
  ring

theorem wave_double {a β R d M p X z : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hx : X ≤ (3*d+1)*M*(R^2*β/a))
    (hw : R^2*β/a ≤ z) (hz : (3*d+1)*M*z ≤ p) :
    X ≤ p :=
  hx.trans ((mul_le_mul_of_nonneg_left hw (by positivity)).trans hz)

theorem tiny_transfer {x y e p : ℝ} (h : x ≤ y+e)
    (hy : y ≤ p/2) (he : e ≤ p/2) : x ≤ p := by linarith

theorem power_delay {x C σ η : ℝ} (hx : 1 ≤ x) (hc : C ≤ x^η)
    (hs : η + η ≤ σ) :
    C*x^η ≤ x^σ := by
  have hp : 0 < x := lt_of_lt_of_le zero_lt_one hx
  apply (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _)).trans
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le hx hs

end ExteriorRead

#print axioms ExteriorRead.wave_price
#print axioms ExteriorRead.wave_single
#print axioms ExteriorRead.wave_double
#print axioms ExteriorRead.tiny_transfer
#print axioms ExteriorRead.power_delay

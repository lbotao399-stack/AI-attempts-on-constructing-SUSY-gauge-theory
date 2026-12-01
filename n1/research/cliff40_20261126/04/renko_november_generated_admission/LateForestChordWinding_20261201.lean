import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

open scoped BigOperators
namespace LateForestChordWinding

theorem dice_cauchy {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i)^2 ≤ (s.card:ℝ) * ∑ i ∈ s, a i^2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) a

theorem two_sector_cauchy (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  nlinarith only [sq_nonneg (a*y-b*x)]

theorem cosine_price_bounds (x : ℝ) (hx : 0≤x) (hx1 : x≤1/2) :
    (23/48)*x^2 ≤ 1-Real.cos x ∧ 1-Real.cos x ≤ (25/48)*x^2 := by
  have hxabs : |x| ≤ 1 := by rw [abs_of_nonneg hx]; linarith
  have hs := Real.cos_bound (x:=x) hxabs
  rw [abs_of_nonneg hx] at hs
  have hh := abs_le.mp hs
  have hx2 : x^2≤1/4 := by
    have hh := pow_le_pow_left₀ hx hx1 2
    norm_num at hh ⊢
    exact hh
  have h4 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg x)
  constructor <;> nlinarith only [hh.1,hh.2,h4]

theorem uniform_angle_gain (ell θ : ℝ) (hell:3≤ell) (hθ:0≤θ)
    (hlo:1/3≤ell*θ) (hhi:ell*θ≤1/2) :
    (1:ℝ)/144 ≤ (1/2)*(1-Real.cos (ell*θ))-ell*(1-Real.cos θ) := by
  have he:0≤ell := by linarith
  have hθhi : θ≤1/2 := by
    have ht:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤ell by linarith) hθ
    linarith only [ht,hhi]
  have h1 := (cosine_price_bounds (ell*θ) (by positivity) hhi).1
  have h2 := mul_le_mul_of_nonneg_left (cosine_price_bounds θ hθ hθhi).2 he
  have h3 : ell*((25/48)*θ^2)≤(25/144)*(ell*θ)^2 := by
    have hh:=mul_nonneg (mul_nonneg he (sub_nonneg.mpr hell)) (sq_nonneg θ)
    nlinarith only [hh]
  have h4 : (1/9:ℝ)≤(ell*θ)^2 := by
    have hm:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/3) hlo 2
    norm_num at hm ⊢
    exact hm
  nlinarith only [h1,h2,h3,h4]

theorem witness_neighbourhood (pd e0 fine dice trace : ℝ)
    (hpd:0≤pd) (h0:e0≤ -pd) (h1:fine≤pd/4)
    (h2:dice≤pd/32) (h3:trace≤pd/32) :
    e0+fine+dice+trace ≤ -pd/2 := by linarith

theorem negative_s_squeeze (s p x δ v : ℝ) (hs:s≤0) (hp:0≤p)
    (hx: x≤δ) (hl:s*p*x≤v) (hu:v≤0) :
    s*p*δ≤v ∧ v≤0 := by
  have hsp : s*p≤0 := mul_nonpos_of_nonpos_of_nonneg hs hp
  exact ⟨(mul_le_mul_of_nonpos_left hx hsp).trans hl,hu⟩

theorem polylog_energy_price (N ell K C p E A r : ℝ)
    (hN:1≤N) (_hell:0≤ell) (hell:ell≤N)
    (hK0:0≤K) (hK:K≤C*N^2) (_hC:0≤C) (hp:0≤p)
    (hE0:0≤E) (hE:E≤A*N*r) (_hA:0≤A) (_hr:0≤r) :
    (ell+p*K^2)*E ≤ A*(1+p*C^2)*N^5*r := by
  have hN0:0≤N := by linarith
  have hN4:N≤N^4 := by
    simpa using pow_le_pow_right₀ hN (show 1≤4 by decide)
  have hK2 := pow_le_pow_left₀ hK0 hK 2
  have hK2' : K^2≤C^2*N^4 := by
    calc
      K^2≤(C*N^2)^2 := hK2
      _ = C^2*N^4 := by ring
  have hfactor:ell+p*K^2≤(1+p*C^2)*N^4 := by
    calc
      ell+p*K^2≤N^4+p*(C^2*N^4) :=
        add_le_add (hell.trans hN4) (mul_le_mul_of_nonneg_left hK2' hp)
      _ = (1+p*C^2)*N^4 := by ring
  calc
    (ell+p*K^2)*E≤((1+p*C^2)*N^4)*(A*N*r) :=
       mul_le_mul hfactor hE hE0 (by positivity)
    _ = A*(1+p*C^2)*N^5*r := by ring

theorem winding_phase (L n w : ℚ) (h:L*n*w≠0):
    (1/(L*n*w))*(L*n*w)=1 := by rw [one_div, inv_mul_cancel₀ h]

theorem positive_rate_error (s p ε : ℝ) :
    p*s*(2-ε)-ε = 2*p*s-ε*(1+p*s) := by ring

#print axioms dice_cauchy
#print axioms two_sector_cauchy
#print axioms cosine_price_bounds
#print axioms uniform_angle_gain
#print axioms witness_neighbourhood
#print axioms negative_s_squeeze
#print axioms polylog_energy_price
#print axioms winding_phase
#print axioms positive_rate_error
end LateForestChordWinding
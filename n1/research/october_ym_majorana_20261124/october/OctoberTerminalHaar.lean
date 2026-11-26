-- SPDX-License-Identifier: Apache-2.0
import OctoberHaarLaplace
import YM.Next.RANK.Determinant

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Rank
open YM YM.Lattice YM.Wilson YM.RG YM.Next.Rank MeasureTheory

/-- Keep the two axial-tree exponents before the extensive simplifications. -/
theorem exact_tree_ratio {G : Gauge} {n : Side} {R : Rep G n} {σ A Λ δ w : ℝ}
    (law : R.Lawful σ A Λ δ w) (O : HaarBudget G) (nonnegative : ∀ U,0≤R.eval U)
    (side : 1<n.val) {g X z : ℝ} (hg : 0<g) (small : g≤R.p.threshold) (scale : R.beta*g^2=1)
    (F : Config G n → ℂ) (hF : Integrable F (prior G n)) (hz : 0≤z)
    (majorant : ∀ U,z*‖F U‖≤Real.exp (R.exponent U+(Fintype.card (Site n):ℝ)*X)) :
    let V := Fintype.card (Site n)
    z*‖∫ U,F U ∂prior G n‖/(∫ U,R.eval U ∂prior G n) ≤
      Real.exp ((V:ℝ)*(2*R.exCost A Λ δ + Fintype.card PlaqAxes +
          R.beta*baseBudget R.clip A g + X)) *
      (O.big / (strength R.clip)^G.lieDim)^(3*V-3) /
      (O.small^(3*V+1)*g^(4*G.lieDim)) := by
  intro V
  let u := 3*V-3
  let l := 3*V+1
  have hV : 0<V := Fintype.card_pos
  have hl : l=u+4 := by dsimp [l,u]; omega
  have sup := numerator law O side hg small scale F hF hz majorant
  have inf := vacuum_bound law O nonnegative hg small scale
  have hLo : 0<O.small := O.positive
  have hc : 0<strength R.clip := strength_pos _
  have positive : 0 < (∫ U,R.eval U ∂prior G n) :=
    (mul_pos (Real.exp_pos _) (pow_pos (mul_pos hLo (pow_pos hg _)) _)).trans_le inf
  let e := R.exCost A Λ δ
  let a := Fintype.card PlaqAxes
  let v := R.beta*baseBudget R.clip A g
  let num := Real.exp (R.scalar+(V:ℝ)*(e+(a:ℝ)+X))*
    (O.big*(g/strength R.clip)^G.lieDim)^u
  let den := Real.exp (R.scalar-(V:ℝ)*(e+v))*(O.small*g^G.lieDim)^l
  have hn : 0≤num := by
    have hb : 0≤O.big := zero_le_one.trans O.big_ge
    dsimp only [num]; positivity
  have hd : 0<den := by dsimp only [den]; positivity
  calc
    _ ≤ num/den := div_le_div₀ hn sup hd inf
    _ = _ := by
      change (Real.exp _ * (O.big*(g/strength R.clip)^G.lieDim)^u) /
        (Real.exp _ * (O.small*g^G.lieDim)^l) = _
      rw [mul_div_mul_comm,← Real.exp_sub]
      have expEq : R.scalar+(V:ℝ)*(e+(a:ℝ)+X)-(R.scalar-(V:ℝ)*(e+v)) =
          (V:ℝ)*(2*e+(a:ℝ)+v+X) := by ring
      rw [expEq,div_pow,show O.big*(g^G.lieDim / strength R.clip^G.lieDim) =
        (O.big/strength R.clip^G.lieDim)*g^G.lieDim by ring,mul_pow,mul_pow]
      change Real.exp _*((_ * (g^G.lieDim)^u)/(O.small^l * (g^G.lieDim)^l))=
        Real.exp _* _/(O.small^l*g^(4*G.lieDim))
      have four : (g^G.lieDim)^4=g^(4*G.lieDim) := by rw [← pow_mul,Nat.mul_comm]
      rw [hl,pow_add (g^G.lieDim),four]
      dsimp only [e,a,v,u]
      field_simp [ne_of_gt hg, ne_of_gt hLo, ne_of_gt hc]

/-- The original upper bound follows by retaining the exact finite correction
    to its exponent from the Haar and tree constants. -/
theorem determinant {G : Gauge} {n : Side} {R : Rep G n} {σ A Λ δ w : ℝ}
    (h : R.Lawful σ A Λ δ w) (O : HaarBudget G) (hn : ∀ U,0≤R.eval U)
    (hn' : 1 < n.val) {g X z : ℝ}
    (hg : 0<g) (he : g≤R.p.threshold) (hm : R.beta*g^2=1)
    (F : Config G n → ℂ) (hI : Integrable F (prior G n)) (hz : 0≤z)
    (H : ∀ U,z*‖F U‖≤ Real.exp (R.exponent U+(Fintype.card (Site n):ℝ)*X)) :
    z*‖∫ U,F U ∂prior G n‖/(∫ U,R.eval U∂prior G n)≤
    Real.exp ((Fintype.card (Site n):ℝ)*protection O R A Λ δ X g-4*G.lieDim*Real.log g) := by
  let V := Fintype.card (Site n)
  have hV : 0<V := Fintype.card_pos
  let u := 3*V-3
  let l := 3*V+1
  let D := 2*R.exCost A Λ δ + (Fintype.card PlaqAxes : ℝ) + R.beta*baseBudget R.clip A g + X
  let c := O.big / (strength R.clip)^G.lieDim
  have hc : 0<c := div_pos (zero_lt_one.trans_le O.big_ge) (pow_pos (strength_pos _) _)
  have logc : Real.log c=ent O R.clip := by dsimp [c,ent]; rw [Real.log_div (zero_lt_one.trans_le O.big_ge).ne' (pow_pos (strength_pos _) _).ne',Real.log_pow]
  have hc1 : 1≤c := (one_le_div (pow_pos (strength_pos _) _)).mpr
    ((pow_le_one₀ (strength_pos _).le (strength_le_one _) (n:=G.lieDim)).trans O.big_ge)
  have logpos := Real.log_nonneg hc1
  have logneg := Real.log_nonpos O.positive.le O.small_le
  have ucap : (u:ℝ)≤3*(V:ℝ) := by exact_mod_cast (show u≤3*V by dsimp [u]; omega)
  have lcap : (l:ℝ)≤4*(V:ℝ) := by exact_mod_cast (show l≤4*V by dsimp [l]; omega)
  apply (exact_tree_ratio h O hn hn' hg he hm F hI hz H).trans
  change Real.exp ((V:ℝ)*D)*c^u/(O.small^l*g^(4*G.lieDim)) ≤ _
  rw [← Real.exp_log hc,← Real.exp_nat_mul,← Real.exp_log O.positive,
    ← Real.exp_nat_mul,← Real.exp_log hg,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  simp only [Real.exp_log hg]
  rw [Real.exp_le_exp]
  change _ ≤ (V:ℝ)*(D+3*ent O R.clip-4*Real.log O.small)-4*G.lieDim*Real.log g
  rw [← logc]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ucap logpos,
    mul_le_mul_of_nonpos_right lcap logneg]

end OctoberRecovery.Rank
#print axioms OctoberRecovery.Rank.exact_tree_ratio
#print axioms OctoberRecovery.Rank.determinant

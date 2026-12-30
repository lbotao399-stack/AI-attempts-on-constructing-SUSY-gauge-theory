import PaperStep13RadiusGrowth
import XuGap.ActualU03SuperlogDelay948

/-! The actual original fixed reference delay yields the radius
increment and prefix self-map reserve of (5), not just an assumed
sum of correction magnitudes. -/
noncomputable section
open scoped BigOperators
namespace Paper.Step13RadiusAssembly
open XuGap.ActualU03RadiusBudget948 XuGap.ActualU03SuperlogDelay948

theorem fixed_radius_increment (x ell C:ℝ)
    (hx:0<x) (he:0<ell) (hC:0≤C) (hxe:ell≤x)
    (hZ:60*(2:ℝ)^29≤Z x)
    (hlog:2≤Real.log x) (hz:66≤Real.log (Real.log x))
    (hbig:400*C≤ell*Real.exp ((Real.log (Real.log x))^2/2)) :
    4*correction C x≤radius (x+ell)-radius x := by
  let b:=Z (x+ell)
  have hlog2 : Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at h
    exact h
  have hL : Real.log (x+ell)≤Real.log (2*x):=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num) hx.ne'] at hL
  have hZclose : b≤2*Z x:=by dsimp [b,Z]; linarith
  have hbl : 1≤b:=by
    dsimp [b,Z]
    linarith [Real.log_le_log hx (show x≤x+ell by linarith)]
  have hb : 0<b:=by linarith
  have hd : 0≤correction C x:=by unfold correction scaleS; positivity
  have hdelay:=explicit_delay x ell C hx he hC hxe hlog hz hbig
  change 400*correction C x*b^32≤ell at hdelay
  have hcoef : (8:ℝ)≤400*b^2 := by
    nlinarith only [hbl,sq_nonneg (b-1)]
  have h1 : 4*correction C x≤ell/(2*b^30) := by
    apply (le_div_iff₀ (by positivity : 0<2*b^30)).2
    calc
      _=8*(correction C x*b^30):=by ring
      _≤(400*b^2)*(correction C x*b^30):=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _=400*correction C x*b^32:=by ring
      _≤ell:=hdelay
  have hg := Paper.Step13RadiusGrowth.radius_growth_adjacent x (x+ell) hx
    (by linarith) hZ hZclose
  change (x+ell-x)/(2*b^30)≤radius (x+ell)-radius x at hg
  rw [show x+ell-x=ell by ring] at hg
  exact h1.trans hg

theorem prefix_radius_reserve (r d : ℕ→ℝ)
    (h : ∀ j,4*d j≤r (j+1)-r j) :
    ∀ n,∑ j∈Finset.range n,d j≤(r n-r 0)/4 := by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [Finset.sum_range_succ]
    linarith [h n]

end Paper.Step13RadiusAssembly
#print axioms Paper.Step13RadiusAssembly.fixed_radius_increment
#print axioms Paper.Step13RadiusAssembly.prefix_radius_reserve

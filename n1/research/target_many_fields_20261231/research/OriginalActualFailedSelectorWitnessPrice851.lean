import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual failed secondary-selector witness price of original (10.7).
The literal relaxed test precedes all numerical path sums. Count actual
failure sites using their true strong witness ball, with fixed physical
four-dimensional native ball cardinal donor. No independent failed-count
or uncut strong quadratic reserve is assumed. -/
namespace XuGap.ActualFailedSelectorWitnessPrice851
open scoped BigOperators
noncomputable section

/-- Exact finite scalar bound behind the four-dimensional log-radius
count; a fixed constant, no asymptotic estimate. -/
theorem one_log_four_le (x:ℝ)(hx:1≤x):
    (1+Real.log x)^4≤256*x:=by
  have hx0:0<x:=lt_of_lt_of_le (by norm_num) hx
  let u:=Real.exp (Real.log x/4)
  have hu:0<u:=Real.exp_pos _
  have hl:Real.log u=Real.log x/4:=Real.log_exp _
  have hlog:=Real.log_le_sub_one_of_pos hu
  rw [hl] at hlog
  have h:1+Real.log x≤4*u:=by linarith only [hlog]
  have h0:0≤1+Real.log x:=by linarith [Real.log_nonneg hx]
  have hp:=pow_le_pow_left₀ h0 h 4
  have hu4:u^4=x:=by
    dsimp [u]
    rw [←Real.exp_nat_mul]
    convert Real.exp_log hx0 using 2
    ring
  calc
    _ ≤ (4*u)^4:=hp
    _ = 256*u^4:=by ring
    _ = _ :=by rw [hu4]

variable {F:Type} [Fintype F] [DecidableEq F]

/-- Exact actual retained selector failure, not a numerical zero test. -/
def failed (t rsel:ℝ)(d:F→F→ℝ)(r:F→ℝ):Finset F:=by
  classical
  exact Finset.univ.filter fun p=>¬∀ z:F,r z≤t*Real.exp (d p z/rsel)

def strong (t:ℝ)(r:F→ℝ):Finset F:=by
  classical
  exact Finset.univ.filter fun z=>t<r z

def ball (d:F→F→ℝ)(z:F)(R:ℝ):Finset F:=by
  classical
  exact Finset.univ.filter fun p=>d p z≤R

omit [DecidableEq F] in
/-- A failed actual test supplies a genuine strong source and its
literal logarithmic-radius distance bound. -/
theorem failed_has_strong_witness (t rsel:ℝ)(ht:0<t)(hs:0<rsel)
    (d:F→F→ℝ)(hd:∀ p z,0≤d p z)(r:F→ℝ)(p:F)
    (hp:p∈failed t rsel d r):
    ∃ z∈strong t r,p∈ball d z (rsel*Real.log (r z/t)):=by
  classical
  have h:¬∀ z:F,r z≤t*Real.exp (d p z/rsel):=(Finset.mem_filter.mp hp).2
  obtain ⟨z,hz⟩:=not_forall.mp h
  have hstrict:t*Real.exp (d p z/rsel)<r z:=lt_of_not_ge hz
  have hexp:1≤Real.exp (d p z/rsel):=Real.one_le_exp_iff.mpr (div_nonneg (hd p z) hs.le)
  have hstrong:t<r z:=(by simpa using mul_le_mul_of_nonneg_left hexp ht.le : t≤t*Real.exp (d p z/rsel)).trans_lt hstrict
  have hdiv:Real.exp (d p z/rsel)<r z/t:=by
    exact (lt_div_iff₀ ht).2 (by simpa [mul_comm] using hstrict)
  have hlog:d p z/rsel<Real.log (r z/t):=(Real.lt_log_iff_exp_lt (div_pos (ht.trans hstrong) ht)).2 hdiv
  have hdist:d p z<rsel*Real.log (r z/t):=by
    have hh: d p z<Real.log (r z/t)*rsel :=(div_lt_iff₀ hs).1 hlog
    simpa [mul_comm] using hh
  exact ⟨z,by simp [strong,hstrong],by simp [ball,hdist.le]⟩

/-- Actual omitted selector count from its literal witness distance
and the native four-dimensional physical ball-cardinality input.
Only the true strong radii are counted in the price. -/
theorem failed_count_weighted (t rsel C:ℝ)(ht:0<t)(hs:0<rsel)(hC:0≤C)
    (d:F→F→ℝ)(hd:∀ p z,0≤d p z)(r:F→ℝ)
    (hBall:∀ z R,0≤R→((ball d z R).card:ℝ)≤C*(1+R)^4):
    ((failed t rsel d r).card:ℝ)≤
      256*C*(max 1 rsel)^4*(∑ z∈strong t r,r z/t):=by
  classical
  let S:=strong t r
  let B:=fun z:F=>ball d z (rsel*Real.log (r z/t))
  have hsub:failed t rsel d r⊆S.biUnion B:=by
    intro p hp
    obtain ⟨z,hz,hb⟩:=failed_has_strong_witness t rsel ht hs d hd r p hp
    exact Finset.mem_biUnion.mpr ⟨z,hz,hb⟩
  have hcount:((failed t rsel d r).card:ℝ)≤∑ z∈S,((B z).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  refine hcount.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hz
  have hz':t<r z:=(Finset.mem_filter.mp hz).2
  have hx:1≤r z/t:=(le_div_iff₀ ht).2 (by simpa using hz'.le)
  have hl:0≤Real.log (r z/t):=Real.log_nonneg hx
  have hR:0≤rsel*Real.log (r z/t):=mul_nonneg hs.le hl
  have hm:0≤max 1 rsel:=le_trans (by norm_num) (le_max_left _ _)
  have h1:1+rsel*Real.log (r z/t)≤(max 1 rsel)*(1+Real.log (r z/t)):=by
    have h2:=mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) rsel) hl
    have h3:1≤max 1 rsel:=le_max_left _ _
    nlinarith only [h2,h3]
  have hpow:=pow_le_pow_left₀ (show 0≤1+rsel*Real.log (r z/t) by linarith only [hR]) h1 4
  have h4:=one_log_four_le (r z/t) hx
  calc
    _ ≤ C*(1+rsel*Real.log (r z/t))^4:=hBall z _ hR
    _ ≤ C*((max 1 rsel)*(1+Real.log (r z/t)))^4:=mul_le_mul_of_nonneg_left hpow hC
    _ = (C*(max 1 rsel)^4)*(1+Real.log (r z/t))^4:=by ring
    _ ≤ (C*(max 1 rsel)^4)*(256*(r z/t)):=mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ :=by ring

/-- Count price is exactly linear in the true raw strong radii after
multiplying by the actual t² per failure reserve. -/
theorem failed_count_t2_price (t rsel C:ℝ)(ht:0<t)(hs:0<rsel)(hC:0≤C)
    (d:F→F→ℝ)(hd:∀ p z,0≤d p z)(r:F→ℝ)
    (hBall:∀ z R,0≤R→((ball d z R).card:ℝ)≤C*(1+R)^4):
    t^2*((failed t rsel d r).card:ℝ)≤
      256*C*(max 1 rsel)^4*t*(∑ z∈strong t r,r z):=by
  have hc:=mul_le_mul_of_nonneg_left (failed_count_weighted t rsel C ht hs hC d hd r hBall) (sq_nonneg t)
  calc
    _ ≤ t^2*(256*C*(max 1 rsel)^4*(∑ z∈strong t r,r z/t)):=hc
    _ = _ :=by rw [←Finset.sum_div]; field_simp [ht.ne']

end
end XuGap.ActualFailedSelectorWitnessPrice851
#print axioms XuGap.ActualFailedSelectorWitnessPrice851.one_log_four_le
#print axioms XuGap.ActualFailedSelectorWitnessPrice851.failed_has_strong_witness
#print axioms XuGap.ActualFailedSelectorWitnessPrice851.failed_count_weighted
#print axioms XuGap.ActualFailedSelectorWitnessPrice851.failed_count_t2_price

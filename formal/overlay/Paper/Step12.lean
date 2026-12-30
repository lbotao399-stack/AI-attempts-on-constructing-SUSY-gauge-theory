import Paper.Step13

/-! # Step 12: the coupling -/
noncomputable section
set_option maxRecDepth 3000
namespace Paper
open YM YM.CF YM.CF.Py YM.CF.Py.Rate YM.CF.Py.Rate.LocalLimit YM.CF.Vale Filter Finset
open scoped Topology

namespace Ladder
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : Ladder P m k)

/-- The change of `1/g²` from scale `j` to scale `j+1` that the integral over the fluctuations of the gauge field gives at the one-loop order. -/
def gaugeChange (_ : Ladder P m k) (j : ℕ) : ℝ := -P.V.L.charge (k-1-j)/4
/-- The change of `1/g²` from scale `j` to scale `j+1` that the determinant of the gluino fluctuations gives. -/
def gluinoChange (j : ℕ) : ℝ := -H.gluino.shift j/4

lemma oneLoop_parts (j : ℕ) : H.oneLoop j = -(4*(H.gaugeChange j+H.gluinoChange j)) := by
  unfold oneLoop gaugeChange gluinoChange
  ring
end Ladder

namespace History
variable {P : Setting} {m : ℕ+} {k : ℕ} (H : History P m k)
lemma change (j : ℕ) (hj : j<k) :
    |H.inverseCoupling (j+1)-H.inverseCoupling j-(H.gaugeChange j+H.gluinoChange j)| ≤ P.δ (P.expected j)/4 := by
  have a := H.steps.due.fee j hj
  have b := H.steps.pull.shift j hj
  have c := H.steps.pull.price j hj
  have e : H.inverseCoupling (j+1)-H.inverseCoupling j-(H.gaugeChange j+H.gluinoChange j)=H.steps.fee j/4 := by
    unfold inverseCoupling couplings Ladder.gaugeChange Ladder.gluinoChange Ladder.gluino
    unfold Gold.Last.move at a
    dsimp only
    linarith
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact div_le_div_of_nonneg_right c (by norm_num)

lemma window {j n : ℕ} (h : j+n ≤ k) :
    |H.inverseCoupling (j+n)-H.inverseCoupling j-(∑ i ∈ range n, H.gaugeChange (j+i)+∑ i ∈ range n, H.gluinoChange (j+i))| ≤
      ∑ i ∈ range n, P.δ (P.expected (j+i))/4 := by
  have e : H.inverseCoupling (j+n)-H.inverseCoupling j=∑ i ∈ range n, (H.inverseCoupling (j+i+1)-H.inverseCoupling (j+i)) :=
    (sum_range_sub (fun i => H.inverseCoupling (j+i)) n).symm
  rw [e,← sum_add_distrib,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  have := mem_range.mp hi
  exact H.change (j+i) (by omega)
end History

lemma gauge_unit (P : Setting) : billX P.R.L = 4*(22/3/(8*Real.pi^2)*Real.log P.ratio) := by
  unfold billX Gauge.slopeConstant Setting.ratio
  rw [Thera.hut_k]
  ring

lemma gluino_unit (P : Setting) : billC P.R.L = 4*(4/3/(8*Real.pi^2)*Real.log P.ratio) := by
  unfold billC Cascade.spiceM Setting.ratio
  ring

/-- **Step 12.** `b` is the ratio of the block steps. The change of the inverse coupling `1/g²` over the `n` steps between the scales `j` and `j+n` is a sum of two
parts, up to errors that tend to zero with increasing `j`. The part from the gauge field is `(22/3)/(8π²) · n log b` up to a bounded term, and the part from
the gluino is `-(4/3)/(8π²) · n log b` up to a bounded term. The bounds do not depend on the period, the number `k` of steps or the scales. The total coefficient is `6`. -/
theorem step12 (P : Setting) : ∃ (C : ℝ) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ (m : ℕ+) (k : ℕ) (H : History P m k) (j n : ℕ), j+n ≤ k →
      |∑ i ∈ range n, H.gaugeChange (j+i)-22/3/(8*Real.pi^2)*(n*Real.log P.ratio)| ≤ C ∧
      |∑ i ∈ range n, H.gluinoChange (j+i)+4/3/(8*Real.pi^2)*(n*Real.log P.ratio)| ≤ C ∧
      |H.inverseCoupling (j+n)-H.inverseCoupling j-(∑ i ∈ range n, H.gaugeChange (j+i)+∑ i ∈ range n, H.gluinoChange (j+i))| ≤ ∑ i ∈ range n, e (j+i) ∧
      |H.inverseCoupling (j+n)-H.inverseCoupling j-6/(8*Real.pi^2)*(n*Real.log P.ratio)| ≤ 2*C+∑ i ∈ range n, e (j+i) := by
  obtain ⟨C₁,h₁⟩ := ExactRunning.gold_reverse P.V.L P.chart
  refine ⟨max C₁ P.W.z/4,fun j => P.δ (P.expected j)/4,?_,fun m k H j n h => ?_⟩
  · simpa using P.error_zero.div_const 4
  have a : |∑ i ∈ range n, H.gaugeChange (j+i)-22/3/(8*Real.pi^2)*(n*Real.log P.ratio)| ≤ max C₁ P.W.z/4 := by
    have q := h₁ k j n h
    have u : (n:ℝ)*ExactRunning.owes SU.group P.R.L=n*(4*(22/3/(8*Real.pi^2)*Real.log P.ratio)) := by rw [← gauge_unit P]; rfl
    rw [u] at q
    have v : ∑ i ∈ range n, H.gaugeChange (j+i)=(-∑ i ∈ range n, P.V.L.charge (k-1-(j+i)))/4 := by
      unfold Ladder.gaugeChange
      rw [← sum_neg_distrib,sum_div]
    rw [v,show (-∑ i ∈ range n, P.V.L.charge (k-1-(j+i)))/4-22/3/(8*Real.pi^2)*(n*Real.log P.ratio)=
      (-∑ i ∈ range n, P.V.L.charge (k-1-(j+i))-n*(4*(22/3/(8*Real.pi^2)*Real.log P.ratio)))/4 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right (q.trans (le_max_left _ _)) (by norm_num)
  have b : |∑ i ∈ range n, H.gluinoChange (j+i)+4/3/(8*Real.pi^2)*(n*Real.log P.ratio)| ≤ max C₁ P.W.z/4 := by
    have q := P.W.pose (H.month.large.trans H.fits.1) k j n h
    rw [gluino_unit P] at q
    have v : ∑ i ∈ range n, H.gluinoChange (j+i)+4/3/(8*Real.pi^2)*(n*Real.log P.ratio)=
        -((∑ i ∈ range n, H.gluino.shift (j+i)-n*(4*(4/3/(8*Real.pi^2)*Real.log P.ratio)))/4) := by
      unfold Ladder.gluinoChange Ladder.gluino
      rw [← sum_div,sum_neg_distrib]
      ring
    rw [v,abs_neg,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact div_le_div_of_nonneg_right (q.trans (le_max_right _ _)) (by norm_num)
  have c := H.window h
  refine ⟨a,b,c,?_⟩
  rw [abs_le] at a b c ⊢
  have r : 6/(8*Real.pi^2)*(n*Real.log P.ratio)=22/3/(8*Real.pi^2)*(n*Real.log P.ratio)-4/3/(8*Real.pi^2)*(n*Real.log P.ratio) := by ring
  constructor <;> linarith [a.1,a.2,b.1,b.2,c.1,c.2]
end Paper

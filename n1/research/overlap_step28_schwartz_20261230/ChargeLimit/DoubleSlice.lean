import ChargeLimit.PositiveKernel
import ChargeLimit.TubeMoment

/-! Two independent disk variables are needed to continue a
reflected Gram form. At conjugate endpoints both halves land
on exactly the original shifted boundary. -/
noncomputable section
open Paper Filter Complex
open scoped Topology ComplexConjugate Real
namespace ChargeLimit.Reflection
open Ordered
variable {k : ℕ} {ε R : ℝ}

def selectTime (c : ℝ) (p j : ℕ) (v w : ℂ) : ℂ :=
  if j < p then -chart c v else chart c w

def splitPath (ε R : ℝ) (p : ℕ) (v w : ℂ) (x : Points k) : ComplexPoints k :=
  fun i μ => if μ = 3 then selectTime (speed ε R) p i.val v w * x i 3 - tick ε i * I else x i μ

lemma chart_conj_endpoint {c : ℝ} (hc : 0 < c) : chart c (conj (endpoint c)) = -1 := by
  have he : conj (endpoint c) = -endpoint c := by simp [endpoint]
  rw [he,← chart_endpoint hc]
  simp [chart,sub_eq_add_neg]
  ring

lemma split_end (he : 0 < ε) (hR : 0 ≤ R) (p : ℕ) (x : Points k) :
    splitPath ε R p (conj (endpoint (speed ε R))) (endpoint (speed ε R)) x = shifted ε x := by
  rw [← path_end he hR]
  funext i μ
  simp [splitPath,path,selectTime,chart_conj_endpoint (speed_pos he hR),
    chart_endpoint (speed_pos he hR)]

lemma margin (he : 0 < ε) (hR : 0 ≤ R) (p j : ℕ) (v w : ℂ) {u : ℝ} (hu : |u| ≤ R) :
    |(selectTime (speed ε R) p j v w).im * u| < ε/2 := by
  have hc : |(selectTime (speed ε R) p j v w).im| ≤ speed ε R * (2*π) := by
    unfold selectTime
    split
    · rw [neg_im,abs_neg]
      exact chart_bound (speed_pos he hR) _
    exact chart_bound (speed_pos he hR) _
  rw [speed,div_mul_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0)] at hc
  rw [abs_mul]
  apply (mul_le_mul hc hu (abs_nonneg _) (by positivity)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  nlinarith

lemma split_inside (he : 0 < ε) (hR : 0 ≤ R) (p : ℕ) (v w : ℂ)
    {x : Points k} (hx : ‖x‖ ≤ R) : splitPath ε R p v w x ∈ tube k := by
  let a (i : Fin k) := (selectTime (speed ε R) p i.val v w).im * x i 3
  have ha (i : Fin k) : |a i| < ε/2 :=
    margin he hR p i.val v w ((Real.norm_eq_abs _).symm.le.trans
      ((PiLp.norm_apply_le (x i) 3).trans ((norm_le_pi_norm x i).trans hx)))
  intro i j hij
  let d := a i - tick ε i - (a j - tick ε j)
  have hd : d < 0 := by
    unfold d
    linarith [(abs_lt.mp (ha i)).2,(abs_lt.mp (ha j)).1,gap he hij]
  have ht (μ : Fin 4) :
      (splitPath ε R p v w x i μ - splitPath ε R p v w x j μ).im =
        if μ = 3 then d else 0 := by
    by_cases hm : μ = 3 <;> simp [splitPath,hm,d,a]
  constructor
  · simpa only [ht,if_true] using hd
  · simp only [lorentzForm,ht]
    simpa [metric,Fin.sum_univ_four,pow_two] using sq_pos_of_ne_zero hd.ne

lemma split_diff (ε R : ℝ) (p : ℕ) (x : Points k) :
    DifferentiableOn ℂ (fun b : ℂ × ℂ => splitPath ε R p b.1 b.2 x) (disk ×ˢ disk) := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro μ
  have ht : DifferentiableOn ℂ (fun b : ℂ × ℂ => selectTime (speed ε R) p i.val b.1 b.2)
      (disk ×ˢ disk) := by
    by_cases h : i.val < p
    · simp only [selectTime,if_pos h]
      exact ((chart_diff _).comp differentiableOn_fst (fun _ hm => hm.1)).neg
    simp only [selectTime,if_neg h]
    exact (chart_diff _).comp differentiableOn_snd (fun _ hm => hm.2)
  by_cases hm : μ = 3
  · simp only [splitPath,if_pos hm]
    exact (ht.mul_const _).sub_const _
  simp only [splitPath,if_neg hm]
  exact differentiableOn_const _

end ChargeLimit.Reflection

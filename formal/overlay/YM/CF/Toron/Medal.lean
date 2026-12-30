import YM.CF.Toron.Share
import YM.CF.Sods.Knot

/-!
# A good gauge field lies near a good flat background

If a gauge field is good and a gauge transformation brings it close to a flat background, then the
shifted momenta of that background are away from zero (`Medal`).
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.Toron
open Function Filter Metric Finset Kea Lat Lattice Laurent Fir Rush Tulip Cube SU Sods
open scoped BigOperators Matrix Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {N : Side}

lemma tax_line (d : Candle) (a : Axis) (k : ℕ) (x : Site N) : travel (tax d) x (straight a k)=waveG (d a)^k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [straight,List.replicate_succ,travel,ih,Step.pos_read,pow_succ']; rfl

lemma half_ball (d : Candle) (a : Axis) : ‖BallG N d (0,0) a+1‖=2*|half (ring a (tax d (N:=More N)) 0)| := by
  set z : ℂ := pw ((d a).val 0)^(More N).val with hz
  have hz1 : ‖z‖=1 := by rw [hz,norm_pow,pw_norm,one_pow]
  have e1 : fund (ring a (tax d (N:=More N)) 0) 0 0=z := by
    unfold ring
    have k (m : ℕ) : fund (waveG (d a)^m)=Matrix.diagonal (fun i => pw ((d a).val i)^m) := by
      induction m with
      | zero => rw [pow_zero,fund_one]; simp
      | succ m ih => rw [pow_succ,fund_mul,ih,wave_id,Matrix.diagonal_mul_diagonal]; rfl
    rw [tax_line,k,Matrix.diagonal_apply_eq]
  have e2 : BallG N d (0,0) a=z*z := by
    have r : rise d (0,0) a=(d a).val 0+(d a).val 0+((d a).val 0+(d a).val 0) := by simp [rise,pulse,freqD]
    have m : (More N).val=N.val*2 := rfl
    unfold BallG; rw [r,phase_a,phase_a,hz,m,pow_mul]; ring
  have e3 : z*z+1=z*((2*z.re:ℝ):ℂ) := by
    have h : z*(starRingEnd ℂ) z=1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz1]; simp
    rw [← h,← mul_add,Complex.add_conj]
  rw [e2,e3,norm_mul,hz1,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold half; rw [e1]

lemma line_near {U V : Bkg N} {z : ℝ} (h : lawnK U V z) (a : Axis) (k : ℕ) (x : Site N) :
    ‖fund (travel U x (straight a k))-fund (travel V x (straight a k))‖ ≤ k*z := by
  have u1 (g : E) : ‖fund g‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (fund_U g)).le
  induction k generalizing x with
  | zero => simp [travel]
  | succ k ih =>
    rw [straight,List.replicate_succ,travel,travel,fund_mul,fund_mul,Step.pos_read,Step.pos_read]
    have e (A B C D : Op F) : A*B-C*D=(A-C)*B+C*(B-D) := by noncomm_ring
    rw [e]
    have k1 : ‖fund (U (x,a))-fund (V (x,a))‖ ≤ z := h (x,a)
    have k2 := ih (x+step a)
    refine (norm_add_le _ _).trans ?_
    have m1 := (norm_mul_le (fund (U (x,a))-fund (V (x,a))) (fund (travel U (x+step a) (straight a k)))).trans
      (mul_le_mul k1 (u1 _) (norm_nonneg _) ((norm_nonneg _).trans k1))
    have m2 := (norm_mul_le (fund (V (x,a))) (fund (travel U (x+step a) (straight a k))-fund (travel V (x+step a) (straight a k)))).trans
      (mul_le_mul (u1 _) k2 (norm_nonneg _) zero_le_one)
    push_cast; exact (add_le_add m1 m2).trans_eq (by ring)

theorem good_medal {δ z : ℝ} (hz : (More N).val*z ≤ δ/4) (h1 : δ ≤ 1) {a b : Axis} {U : Bkg (More N)} (hG : Good a b δ U)
    {f : Cart (More N)} {d : Candle} (h : lawnK (gauge f U) (tax d) z) : Medal N d (δ/2) := by
  obtain ⟨c,hc⟩ : ∃ c,δ/2 ≤ |half (ring c U 0)| := by
    rcases hG with h|h
    · exact ⟨a,h⟩
    · exact ⟨b,h⟩
  have e : half (ring c (gauge f U) 0)=half (ring c U 0) := by
    have : ring c (gauge f U) 0=f 0*ring c U 0*(f 0)⁻¹ := by
      unfold ring; rw [travel_gauge,stop_straight,round]
    rw [this]; exact half_conj _ _
  have k := line_near h c (More N).val 0
  have k2 : |half (ring c (gauge f U) 0)-half (ring c (tax d (N:=More N)) 0)| ≤ δ/4 := by
    refine le_trans ?_ (k.trans hz)
    refine le_trans ?_ (norm_entry (fund (ring c (gauge f U) 0)-fund (ring c (tax d (N:=More N)) 0)) 0 0)
    simpa [half] using Complex.abs_re_le_norm ((fund (ring c (gauge f U) 0)-fund (ring c (tax d (N:=More N)) 0)) 0 0)
  rw [e] at k2
  have k3 : δ/4 ≤ |half (ring c (tax d (N:=More N)) 0)| := by
    have := abs_sub_abs_le_abs_sub (half (ring c U 0)) (half (ring c (tax d (N:=More N)) 0)); linarith
  have k4 : δ/2 ≤ ‖BallG N d (0,0) c+1‖ := by rw [half_ball]; linarith
  rintro ⟨g,i⟩
  obtain rfl := Subsingleton.elim 0 g
  refine ⟨c,?_⟩
  fin_cases i
  · exact k4
  · change δ/2 ≤ ‖BallG N d (0,1) c+1‖; rw [ball_mid]; norm_num; linarith
  · change δ/2 ≤ ‖BallG N d (0,2) c+1‖
    rw [ball_last,show star (BallG N d (0,0) c)+1=star (BallG N d (0,0) c+1) by rw [star_add,star_one],norm_star]; exact k4
end YM.CF.Toron
end

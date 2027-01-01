import FirstPeriod.Transport
import FirstPeriod.Interior
import FirstPeriod.Floors

/-! One period seeds the entire progression for the original P partition. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

def PointFloor (S : Disk fam) (d : ℕ) : Prop :=
  ∃ A : ℝ, ∀ i : ℕ, ∀ᶠ N in atTop, ∃ y ∈ fam.I,
    Real.exp (-(A*S.L (i*d)^4)) ≤ ‖S.FP (i*d) N y‖

theorem enough {A η M V W : ℝ} (a : 0 ≤ A) (v : 0 < V) (w : 81*V ≤ W)
    (h : 4*(M+|η|)+4 ≤ A) (m : 0 ≤ M) :
    η*W+A*V ≤ (A-M-1)/2*W := by
  have hw : 0 < W := by linarith
  have b : 2*η+M+1 ≤ A/2 := by linarith [le_abs_self η]
  nlinarith [mul_le_mul_of_nonneg_right b hw.le, mul_le_mul_of_nonneg_left w a]

theorem point_of_first (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi) (size : PartitionSize S)
    (small : Noncollapse S) (shift : CouplingShift fam l K C₁) (scalar : ScalarShift S l K C₁) :
    PointFloor S (l*K) := by
  obtain ⟨M₀, hM⟩ := size
  obtain ⟨η, sh⟩ := scalar
  have hlo : fam.lo ∈ fam.I := ⟨le_rfl, fam.lt.le⟩
  obtain ⟨b, hb, first⟩ := all_cutoffs hlo (norm_pos_P (S := S) hlo 0) small
  let M := |M₀|
  let A := max (M+1-2*Real.log b) (4*(M+|η|)+4)
  have ma : 0 ≤ M := abs_nonneg _
  have ab : 4*(M+|η|)+4 ≤ A := le_max_right _ _
  have aa : 0 ≤ A := by linarith [abs_nonneg η]
  have vol (i) : S.L i ^ 4 = ((3 : ℝ) ^ i) ^ 4 := by rw [Disk.L, lat.side]
  have vp (i) : 0 < S.L i ^ 4 := by rw [vol]; positivity
  have step (i) : 81*S.L i ^ 4 ≤ S.L (i+l*K) ^ 4 := by
    rw [vol, vol, pow_add, mul_pow, mul_comm]
    have t : (3:ℝ)^1 ≤ 3^(l*K) := pow_le_pow_right₀ (by norm_num) (Nat.mul_pos lat.pos hK)
    have c : (81:ℝ) ≤ (3^(l*K))^4 := (show (81:ℝ) ≤ ((3:ℝ)^1)^4 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) t 4)
    exact mul_le_mul_of_nonneg_left c (by positivity)
  have move (i N : ℕ) {x : ℝ} (hx : x ∈ fam.I) := move_in (S := S) (vp i) ma h0 hI (hM i N).2.1
    (fun z hz => ((hM i N).2.2 z hz).2.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self _) (vp i).le))) aa hx
  suffices H : ∀ i N, ∃ y ∈ Icc (fam.lo+C₁) (fam.hi-C₁),
      Real.exp (-(A*S.L (i*(l*K))^4)) ≤ ‖S.FP (i*(l*K)) N y‖ by
    refine ⟨A, fun i => Eventually.of_forall fun N => ?_⟩
    obtain ⟨y,hy,low⟩ := H i N
    exact ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, low⟩
  intro i
  induction i with
  | zero =>
    intro N
    rw [Nat.zero_mul]
    obtain ⟨y,hy,p⟩ := first N
    apply move 0 N hy
    apply le_trans _ p
    rw [← Real.le_log_iff_exp_le hb, vol, pow_zero, one_pow]
    linarith [show M+1-2*Real.log b ≤ A from le_max_left _ _]
  | succ i ih =>
    intro N
    rw [Nat.succ_mul]
    obtain ⟨y,hy,p⟩ := ih (N+K)
    obtain ⟨x,hx,t⟩ := push_point lat hK h0 shift sh hy p
    exact move _ N hx ((Real.exp_le_exp.mpr (neg_le_neg (enough aa (vp _) (step _) ab ma))).trans t)

end FirstPeriod

#print axioms FirstPeriod.enough
#print axioms FirstPeriod.point_of_first

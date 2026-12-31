import TrialShift.Live

/-! Recover the #2558 hypotheses on the completed rows, preserving one scalar and one bare quotient. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy FirstPeriod
open scoped ENNReal

open SlopeSelection Recon Recon.OnePt RealSlopes

namespace TrialShift

variable {F : CouplingFamily} {S : Disk F} {j l K : ℕ} {C : ℝ}

variable {a b d : ℕ} {A : ℝ}

theorem translated_period (a d : ℕ) (hd : 0 < d) :
    StrictMono (fun i : ℕ => (a+i)*d) :=
  (strict_period hd).comp (fun _ _ h => Nat.add_lt_add_left h a)

theorem ready (lat : Lattices F j l) (hK : 0 < K) (h0 : 0 < C)
    (hI : F.lo + 4*C ≤ F.hi)
    (size : PartitionSize S) (tw : TwistBound S) (sign : EnergyNonneg S)
    (pa : 0 ≤ A) (base : ∀ N, usable S (l*K) K C a b A 0 N)
    (good : ∀ i, ∀ᶠ N in atTop, usable S (l*K) K C a b A i N) :
    RealData (completed S (l*K) K C a b A) := by
  have hd := Nat.mul_pos lat.pos hK
  let G := usable S (l*K) K C a b A
  let u := anchor G K
  let y (i N) := (a+(u i N).1*1)*(l*K)
  let v (i N) := b+(u i N).2
  refine {
    R := S.pos
    lo := S.lo
    hi := S.hi
    C₁ := h0
    space := hI
    kpos := Nat.zero_lt_one
    volume_one := fun i => volume_ge_one lat S _
    volume_step := ?_
    size := live_size lat size base
    point := ?_
    magnetic := ?_
    smooth := ?_
    real := fun i N x hx => original_real S (y i N) (v i N) x hx
    ratio := ?_
    twist := ?_
    rate := ?_
    same := FirstPeriod.same (M := lane S (l*K) K C a b) G (lane_same lat)
    shift := live_shift h0 base
    sign := ?_ }
  · intro i
    change 2 * S.L ((a+i*1)*(l*K))^4 ≤ S.L ((a+(i+1)*1)*(l*K))^4
    rw [Nat.mul_one, Nat.mul_one, ← Nat.add_assoc, Nat.succ_mul, volume_pow lat,
      volume_pow lat, pow_add, mul_pow, mul_comm]
    have o : (3 : ℝ)^1 ≤ 3^(l*K) := pow_le_pow_right₀ (by norm_num) hd
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2 : ℝ) ≤ (3^1)^4)
      (pow_le_pow_left₀ (by norm_num) o _)) (by positivity)
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,_,m⟩ := live_price lat pa base i N
    exact ⟨x, by rw [abs_of_nonneg (S.lo.trans hx.1)]; exact hx.2.trans S.hi, m⟩
  · intro i N δ hδ
    change (S.model (l*K) K C).rat (y i N) (v i N) δ =
      (S.FP (y i N) (v i N) δ).re / (S.F (y i N) (v i N) δ).re
    rw [model_rat S hδ, S.F_eq _ _ δ hδ, S.FP_eq _ _ δ hδ, Complex.ofReal_re,
      Complex.ofReal_re, mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq F δ _ _).2]
    rfl
  · intro i δ hδ ε hε
    have t : Tendsto (fun N => b+N) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_add_left N b) tendsto_id
    filter_upwards [anchor_eventual good K i, t.eventually (tw ((a+i)*(l*K)) δ hδ ε hε)]
      with N hn ht
    simp only [completed, rows, readRow, lane, hn, Nat.mul_one, S.FP_eq _ _ δ hδ,
      S.F_eq _ _ δ hδ, Complex.ofReal_re]
    exact ht
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,p,_⟩ := live_price lat pa base i N
    exact ⟨x,hx,p⟩
  · intro i N x hx
    exact original_smooth S (k := l*K) (K := K) (C₁ := C) (y i N) (v i N) x hx
  · obtain ⟨c,hc,D,H⟩ := F.rate
    refine ⟨c,hc,D,fun i N x hx z hz hxz => ?_⟩
    change c*(z-x) ≤ (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ∧
      (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ≤ D*(z-x)
    rw [S.b_eq _ _ x hx, S.b_eq _ _ z hz]
    exact H _ _ x hx z hz hxz
  · intro B ε hε
    filter_upwards [(translated_period a _ hd).tendsto_atTop.eventually (sign B ε hε)] with i hi
    intro δ hδ c hc H r t z
    exact hi δ hδ _ (fun _ _ k => Nat.add_lt_add_left (hc k) b) H r t (late_at good hc hδ z)

end TrialShift

#print axioms TrialShift.translated_period
#print axioms TrialShift.ready

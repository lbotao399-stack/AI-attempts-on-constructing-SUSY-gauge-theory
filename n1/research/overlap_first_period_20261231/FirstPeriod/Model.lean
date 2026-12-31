import FirstPeriod.Six

/-! Apply the selection machinery to an auxiliary completion, with the same volume and coupling where limits are taken. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open LatticeGap LatticeDag LatticeDag.Energy
open SlopeSelection Recon Recon.OnePt

namespace FirstPeriod

variable {fam : CouplingFamily} {S : Disk fam} {j l K : ℕ} {C₁ : ℝ}

theorem strict_period {d : ℕ} (hd : 0 < d) : StrictMono (fun i => i*d) :=
  fun _ _ h => Nat.mul_lt_mul_of_pos_right h hd

theorem model_facts (lat : Lattices fam j l) (hK : 0 < K) (h0 : 0 < C₁)
    (hI : fam.lo + 4*C₁ ≤ fam.hi)
    {W : ℕ → ℕ → ℂ → ℂ} (form : Energy.Formulas S W)
    (e : Six S l K C₁) :
    ∃ G : ℕ → ℕ → Prop, (∀ i, ∀ᶠ N in atTop, G i N) ∧
      Facts (rows (S.model (l*K) K C₁) G) := by
  have size := Energy.partitionSize form partitionHolomorphic e.coupling e.bound
  obtain ⟨A, ha, base, good⟩ := priced_of_point lat size e.twist e.point
  have boxes := lat.twoBoxes hK e.shift
  have hd := Nat.mul_pos lat.pos hK
  let G := Priced S (l*K) A
  let M := S.model (l*K) K C₁
  let u := anchor G K
  let y (i N) := (u i N).1 * (l*K)
  let v (i N) := (u i N).2
  refine ⟨G,good, {
    R := S.pos
    lo := S.lo
    hi := S.hi
    C₁ := h0
    space := hI
    kpos := Nat.zero_lt_one
    volume_one := fun i => volume_ge_one lat S _
    volume_step := ?_
    size := bounded_rows (C₁ := C₁) lat size base
    point := ?_
    magnetic := ?_
    coupling := ?_
    real := fun i N x hx => original_real S (y i N) (v i N) x hx
    ratio := ?_
    twist := ?_
    rate := ?_
    same := FirstPeriod.same (M := M) G fun i N => ratio_congr (boxes.size i N)
    shift := FirstPeriod.shift (M := M) G h0 (original_shift h0 e)
    sign := ?_ }⟩
  · intro i
    change 2 * S.L (i*(l*K))^4 ≤ S.L ((i+1)*(l*K))^4
    rw [Nat.succ_mul, volume_pow lat, volume_pow lat, pow_add, mul_pow, mul_comm]
    have a : (3 : ℝ)^1 ≤ 3^(l*K) := pow_le_pow_right₀ (by norm_num) hd
    exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (2 : ℝ) ≤ (3^1)^4)
      (pow_le_pow_left₀ (by norm_num) a _)) (by positivity)
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,_,a⟩ := high_rows (C₁ := C₁) lat ha base i N
    exact ⟨x, by rw [abs_of_nonneg (S.lo.trans hx.1)]; exact hx.2.trans S.hi, a⟩
  · intro i N δ hδ
    change (S.model (l*K) K C₁).rat (y i N) (v i N) δ = (S.FP (y i N) (v i N) δ).re / (S.F (y i N) (v i N) δ).re
    rw [model_rat S hδ, S.F_eq _ _ δ hδ, S.FP_eq _ _ δ hδ, Complex.ofReal_re,
      Complex.ofReal_re, mul_div_mul_left _ _ (Real.exp_pos _).ne', (ZA_eq fam δ _ _).2]
    rfl
  · intro i δ hδ ε hε
    filter_upwards [anchor_eventual good K i, e.twist (i*(l*K)) δ hδ ε hε] with N hn ht
    change anchor G K i N = (i,N) at hn
    simp only [rows, readRow, Disk.model, hn, S.FP_eq _ _ δ hδ, S.F_eq _ _ δ hδ, Complex.ofReal_re]
    exact ht
  · refine ⟨A, fun i N => ?_⟩
    obtain ⟨x,hx,p,_⟩ := high_rows (C₁ := C₁) lat ha base i N
    exact ⟨x,hx,p⟩
  · obtain ⟨C, hC⟩ := e.coupling
    exact ⟨C, fun i N => hC (y i N) (v i N)⟩
  · obtain ⟨c,hc,D,H⟩ := fam.rate
    refine ⟨c,hc,D,fun i N x hx z hz hxz => ?_⟩
    change c*(z-x) ≤ (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ∧
      (S.b (y i N) (v i N) z).re - (S.b (y i N) (v i N) x).re ≤ D*(z-x)
    rw [S.b_eq _ _ x hx, S.b_eq _ _ z hz]
    exact H _ _ x hx z hz hxz
  · intro B ε hε
    filter_upwards [(strict_period hd).tendsto_atTop.eventually (e.sign B ε hε)] with i hi
    intro δ hδ c hc H r t a
    exact hi δ hδ c hc H r t (model_at S hδ (original_at good hc a))

end FirstPeriod

#print axioms FirstPeriod.strict_period
#print axioms FirstPeriod.model_facts

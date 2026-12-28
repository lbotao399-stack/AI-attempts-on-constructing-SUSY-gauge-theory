import NeutralError

/-!
# A uniform finite lower bound on the two opposite trial columns
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Op Config Site)
variable {n : ℕ} [NeZero n] {F M : Op n} {ε B δ : ℝ} {k : ℕ}

def mixedTest (F : Op n) (w : Fields n) (r : ℝ) : Prop :=
  ∀ p ∈ trialPlus n, (n:ℝ) * ‖⟪p,bandDirac F w⟫_ℂ‖ ≤ r*‖p‖

def responseBound (F : Op n) (ε : ℝ) : Prop :=
  ∀ w ∈ trialMinus n, ∀ r : ℝ, mixedTest F w r → ε*‖w‖ ≤ 32*r

theorem signal_sum (n : ℕ) [NeZero n] (c : Fin 2 → ℂ) (i : Fin 2) :
    ⟪reader n i,∑ j, c j • (signal n ε • sample n (neutralResponse j))⟫_ℂ =
    c i * (signal n ε * ⟪reader n i,reader n i⟫_ℂ) := by
  simp only [inner_sum,inner_smul_right,reader,response_grid]
  simp

theorem signal_test (he : 0 < ε) (i : Fin 2)
    (hr : 1/2 ≤ ‖⟪reader n i,reader n i⟫_ℂ‖) (c : Fin 2 → ℂ) :
    ε/4*‖c i‖ ≤ (n:ℝ) *
      ‖⟪reader n i,∑ j, c j • (signal n ε • sample n (neutralResponse j))⟫_ℂ‖ := by
  rw [signal_sum,norm_mul,norm_mul]
  have a := mul_le_mul (signal_lower (n:=n) he) hr (by norm_num) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right a (norm_nonneg (c i))]

omit [NeZero n] in
theorem signal_loss (err : ∀ j,
    (n:ℝ)*‖bandDirac F (initial n j) - signal n ε • sample n (neutralResponse j)‖ ≤ ε/32)
    (c : Fin 2 → ℂ) :
    (n:ℝ)*‖(∑ j, c j • (signal n ε • sample n (neutralResponse j))) -
       bandDirac F (∑ j, c j • initial n j)‖ ≤ ε/32 * ∑ j, ‖c j‖ := by
  rw [norm_sub_rev,map_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg n)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [map_smul,←smul_sub,norm_smul,mul_left_comm,mul_comm (ε/32)]
  exact mul_le_mul_of_nonneg_left (err j) (norm_nonneg _)

theorem finite_response (he : 0 < ε)
    (norms : ∀ i, 1/2 ≤ ‖⟪reader n i,reader n i⟫_ℂ‖ ∧ ‖reader n i‖ ≤ 2)
    (err : ∀ j, (n:ℝ)*
      ‖bandDirac F (initial n j) - signal n ε • sample n (neutralResponse j)‖ ≤ ε/32) :
    responseBound F ε := by
  intro w hw r h
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hw
  change (∑ j, c j • initial n j) = w at hc
  let p := ∑ j, ‖c j‖
  let v := ∑ j, c j • (signal n ε • sample n (neutralResponse j))
  have a : (n:ℝ)*‖v - bandDirac F w‖ ≤ ε/32*p := by
    rw [←hc]
    exact signal_loss err c
  have hr : 0 ≤ r := by
    have h0 : 0 < ‖reader n 0‖ := by
      by_contra! z
      have t := (norms 0).1
      rw [norm_le_zero_iff.mp z,inner_zero_left,norm_zero] at t
      norm_num at t
    exact nonneg_of_mul_nonneg_left ((by positivity : 0 ≤
      (n:ℝ)*‖⟪reader n 0,bandDirac F w⟫_ℂ‖).trans (h _ (reader_in n 0))) h0
  have row (i : Fin 2) : ε/4*‖c i‖ ≤ 2*(ε/32*p + r) := by
    let x := reader n i
    have b : ‖x‖ ≤ 2 := (norms i).2
    have t := split_norm ⟪x,v⟫_ℂ ⟪x,bandDirac F w⟫_ℂ
    rw [←inner_sub_right] at t
    have s := (norm_inner_le_norm (𝕜:=ℂ) x (v-bandDirac F w)).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))
    have d := (h _ (reader_in n i)).trans (mul_le_mul_of_nonneg_left b hr)
    refine (signal_test he i (norms i).1 c).trans ?_
    change (n:ℝ)*‖⟪x,v⟫_ℂ‖ ≤ _
    linarith only [a,d,mul_le_mul_of_nonneg_left
      (t.trans (add_le_add s le_rfl)) (Nat.cast_nonneg (α:=ℝ) n)]
  have q : ‖w‖ ≤ p := by
    rw [←hc]
    refine (norm_sum_le _ _).trans ?_
    simp only [initial,norm_smul,unit_opposite,mul_one]
    exact le_rfl
  have u : p = ‖c 0‖+‖c 1‖ := Fin.sum_univ_two _
  linarith only [mul_le_mul_of_nonneg_left q he.le,congrArg (ε*·) u,row 0,row 1]

theorem response_delay (B ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
       ∀ (F : Op n) (k : ℕ), moved F ε k |B| → responseBound F ε := by
  obtain ⟨m,a⟩ := readers_norm
  obtain ⟨l,b⟩ := response_error B ε he
  exact ⟨max m l,fun n _ ge _ k t => finite_response he
    (a n ((le_max_left _ _).trans ge)) (b n ((le_max_right _ _).trans ge) _ k t)⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.signal_sum
#print axioms XuGap.MagneticGrid.signal_test
#print axioms XuGap.MagneticGrid.signal_loss
#print axioms XuGap.MagneticGrid.finite_response
#print axioms XuGap.MagneticGrid.response_delay

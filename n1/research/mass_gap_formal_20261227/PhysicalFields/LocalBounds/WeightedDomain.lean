import LocalBounds.TimeEndpoint

/-!
# Discrete energy weights on the original common domain

These weights are unbounded on H. They are defined on the smooth
domain by an absolutely summable series of the physical spectral
pieces. On a single energy cutoff they have a polynomial bound.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    (g : Generators m) (pos : ∀ x : D, 0 ≤ (⟪x,s.energy x⟫_ℂ).re)
    (A : Point s) (f : TimeTest) (n : ℕ)
local notation "OpH" => H →L[ℂ] H

theorem Compose.weighted_sum (s : Sector D) (u : D) :
    Summable fun j : ℕ => (1+(j:ℝ))^n • s.panel j u := by
  refine Summable.of_norm_bounded _ (s.weight_sum u n) (fun j => ?_)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+(j:ℝ))^n)]
  exact le_rfl

def Compose.energyWeight (s : Sector D) (n : ℕ) : D →ₗ[ℂ] H where
  toFun u := ∑' j : ℕ, (1+(j:ℝ))^n • s.panel j u
  map_add' u v := by
    simp only [Submodule.coe_add,map_add,smul_add]
    exact (weighted_sum n s u).tsum_add (weighted_sum n s v)
  map_smul' c u := by
    simp only [Submodule.coe_smul_of_tower,map_smul,RingHom.id_apply]
    simp_rw [smul_comm _ c]
    exact (weighted_sum n s u).tsum_const_smul c

theorem Compose.weight_shell {j : ℕ} {u : D} (hu : u ∈ s.shell j) :
    energyWeight s n u = (1+(j:ℝ))^n • (u:H) := by
  change (∑' k : ℕ, (1+(k:ℝ))^n • s.panel k u) = _
  rw [tsum_eq_single j,s.in_shell.mp hu]
  intro k hk
  have h : s.panel k u = 0 := by
    rw [← s.in_shell.mp hu,← ContinuousLinearMap.mul_apply,s.disjoint hk]
    rfl
  rw [h,smul_zero]

theorem Compose.weight_trunc (s : Sector D) (k : ℕ) (u : D) :
    energyWeight s n (s.trunc k u) =
      ∑ j ∈ Finset.range k, (1+(j:ℝ))^n • s.panel j u := by
  rw [Sector.trunc,map_sum]
  exact Finset.sum_congr rfl fun j _ => weight_shell n (s.part_mem j u)

theorem Compose.weight_limit (s : Sector D) (u : D) :
    Tendsto (fun k => energyWeight s n (s.trunc k u)) atTop (𝓝 (energyWeight s n u)) := by
  simp_rw [weight_trunc]
  exact (weighted_sum n s u).hasSum.tendsto_sum_nat

theorem Compose.weight_cut (he : 0 < e) {u : D} (hu : s.P e u = (u:H)) :
    ‖energyWeight s n u‖ ≤ (1+e)^(n+1) * ‖u‖ := by
  let k := ⌊e⌋₊+1
  have hk : 0 < k := Nat.succ_pos _
  have high : e ≤ (k:ℝ) := by
    dsimp [k]
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one e).le
  have fixed : s.trunc k u = u := by
    rw [s.trunc_cut hk]
    exact Subtype.ext ((congrArg (s.P k) hu.symm).trans ((s.nest he.le high _).trans hu))
  have low : (k:ℝ) ≤ 1+e := by
    dsimp [k]
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact add_le_add_left (Nat.floor_le he.le) _
  conv_lhs => rw [← fixed,weight_trunc]
  calc
    _ ≤ ∑ _j ∈ Finset.range k, (1+e)^n * ‖u‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro j hj
      have h : (j:ℝ) ≤ e := (Nat.cast_le.mpr
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).trans (Nat.floor_le he.le)
      rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (1+(j:ℝ))^n)]
      have z := (s.panel j).le_of_opNorm_le (s.panel_contract j) (u:H)
      rw [one_mul] at z
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _) z
        (norm_nonneg _) (by positivity)
    _ = (k:ℝ) * ((1+e)^n * ‖u‖) := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    _ ≤ (1+e) * ((1+e)^n * ‖u‖) := mul_le_mul_of_nonneg_right low (by positivity)
    _ = _ := by rw [pow_succ']; ring

theorem Compose.weight_move (m : Motion s) (x : Spacetime) (u : D) :
    energyWeight s n (m.move x u) = m.U x (energyWeight s n u) := by
  change (∑' j : ℕ, (1+(j:ℝ))^n • s.panel j (m.move x u)) = _
  apply HasSum.tsum_eq
  apply ((weighted_sum n s u).hasSum.mapL (m.U x)).congr
  intro J
  refine Finset.sum_congr rfl ?_
  intro j _
  refine (map_smul ((m.U x).restrictScalars ℝ) ((1+(j:ℝ))^n) (s.panel j u)).trans ?_
  exact congrArg (fun w : H => (1+(j:ℝ))^n • w)
    (DFunLike.congr_fun (m.panel_action j x).symm (u:H))

#print axioms XuGap.Compose.weighted_sum
#print axioms XuGap.Compose.weight_shell
#print axioms XuGap.Compose.weight_trunc
#print axioms XuGap.Compose.weight_limit
#print axioms XuGap.Compose.weight_cut
#print axioms XuGap.Compose.weight_move
end XuGap

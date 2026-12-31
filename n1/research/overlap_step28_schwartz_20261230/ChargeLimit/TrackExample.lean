import ChargeLimit.Track
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Module.Basic

/-! A warning in the sequence model of rapidly decreasing
coefficients. Each fixed outer index has a finite weight and
zero inner limit. No increasing diagonal works for all tests. -/
noncomputable section
open Filter Set
open scoped Topology
namespace ChargeLimit.Coordinates
variable {p q : (ℕ → Stage) → Prop}

namespace Example

def rapid : Submodule ℝ (ℕ → ℝ) where
  carrier := {u | ∀ m : ℕ, Tendsto (fun j : ℕ => ((j:ℝ)+1)^m * u j) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv m
    simpa only [Pi.add_apply,mul_add,add_zero] using (hu m).add (hv m)
  smul_mem' := by
    intro c u hu m
    simpa only [Pi.smul_apply,smul_eq_mul,mul_zero,mul_left_comm] using (hu m).const_mul c

def read (s : Stage) : rapid →ₗ[ℝ] ℝ where
  toFun u := ((s.2:ℝ)+1)^s.1 * u.val s.2
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp [mul_left_comm]

lemma continuous (s : Stage) : Continuous (read s) :=
  continuous_const.mul ((continuous_apply s.2).comp continuous_subtype_val)

lemma row (u : rapid) (i : ℕ) : Tendsto (fun j => read (i,j) u) atTop (𝓝 0) :=
  u.property i

theorem iterated (u : rapid) : Tendsto (fun s => read s u) nested (𝓝 0) :=
  fun _ ht => nested_iff.mpr (Eventually.of_forall fun i => (row u i) ht)

variable {v : ℕ → ℕ}

lemma reached (hv : StrictMono v) (j : ℕ) : ∃ n, j ≤ v n := ⟨j,hv.id_le j⟩

def rank (hv : StrictMono v) (j : ℕ) := Nat.find (reached hv j)

lemma rank_at (hv : StrictMono v) (n : ℕ) : rank hv (v n) = n :=
  le_antisymm (Nat.find_min' (reached hv (v n)) le_rfl)
    (hv.le_iff_le.mp (Nat.find_spec (reached hv (v n))))

lemma rank_limit (hv : StrictMono v) : Tendsto (rank hv) atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (v n)] with j hj
  exact hv.le_iff_le.mp (hj.trans (Nat.find_spec (reached hv j)))

def adversary (hv : StrictMono v) (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)^(rank hv j / 2)

lemma rapid_adversary (hv : StrictMono v) : adversary hv ∈ rapid := by
  intro m
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · filter_upwards with j
    unfold adversary
    positivity
  filter_upwards [(rank_limit hv).eventually (eventually_ge_atTop (2*(m+1)))] with j hj
  change 2*(m+1) ≤ rank hv j at hj
  have hu : m+1 ≤ rank hv j / 2 := by omega
  unfold adversary
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    ← pow_succ]
  exact pow_le_pow_right₀ (by simp) hu

theorem unbounded (σ : ℕ → Stage) (hi : StrictMono (Prod.fst ∘ σ))
    (hj : StrictMono (Prod.snd ∘ σ)) :
    ∃ u : rapid, Tendsto (fun n => read (σ n) u) atTop atTop := by
  refine ⟨⟨adversary hj,rapid_adversary hj⟩,tendsto_atTop_mono'
    (f₁ := fun n : ℕ => (n:ℝ)) atTop ?_ tendsto_natCast_atTop_atTop⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  change (n:ℝ) ≤ ((↑((σ n).2):ℝ)+1)^(σ n).1 * adversary hj ((Prod.snd ∘ σ) n)
  rw [adversary,rank_at,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have hs : (n:ℝ) ≤ (σ n).2 := by exact_mod_cast hj.id_le n
  have ht : n / 2 + 1 ≤ (σ n).1 := le_trans (by omega) (show n ≤ (σ n).1 from hi.id_le n)
  apply le_trans _ (pow_le_pow_right₀ (by simp) ht)
  rw [pow_succ',Function.comp_apply]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem finite_support (u : rapid) (h : (Function.support u.val).Finite)
    (σ : ℕ → Stage) (hj : StrictMono (Prod.snd ∘ σ)) :
    ∀ᶠ n in atTop, read (σ n) u = 0 := by
  obtain ⟨N,hN⟩ := h.bddAbove
  filter_upwards [hj.tendsto_atTop.eventually (eventually_gt_atTop N)] with n hn
  have hz : u.val (σ n).2 = 0 := by
    by_contra hu
    exact hn.not_ge (hN hu)
  change ((↑((σ n).2):ℝ)+1)^(σ n).1 * u.val (σ n).2 = 0
  rw [hz,mul_zero]

theorem impossible :
    ¬ Track (fun σ => ∀ u : rapid, Tendsto (fun n => read (σ n) u) atTop (𝓝 0)) := by
  intro h
  obtain ⟨σ,hi,hj,hσ⟩ := h.pick
  obtain ⟨u,hu⟩ := unbounded σ hi hj
  obtain ⟨n,hn,ht⟩ := ((hu.eventually (eventually_ge_atTop 1)).and
    ((hσ u).eventually (gt_mem_nhds zero_lt_one))).exists
  exact ht.not_ge hn

end Example
end ChargeLimit.Coordinates

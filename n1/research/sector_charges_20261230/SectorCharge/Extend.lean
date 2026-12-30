import LimitForm.Series

/-! # Operators on a dense space of smooth vectors extend to all smooth vectors

`v X` are the vectors of a dense space and `q X` their images. If each energy norm of `q X` is bounded by an energy norm of `v X`, then `v X ↦ q X`
extends to an operator on all smooth vectors, with the same bounds (`extend`). -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex GoT GoT.PoincareRep LimitForm

namespace SectorCharge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : PoincareRep H}
  {E : Type*} [AddCommGroup E] [Module ℂ E] (v q : E →ₗ[ℂ] U.smooth)

/-- `w` is a limit of `q X` when `v X` tends to `u`. -/
def Rel (u w : U.smooth) : Prop :=
  ∀ k, ∀ s > 0, ∃ X, ‖(U.energy k (u - v X) : H)‖ < s ∧ ‖(U.energy k (w - q X) : H)‖ < s

variable {v q}

omit [CompleteSpace H] in
theorem Rel.add {u w u' w' : U.smooth} (h : Rel v q u w) (h' : Rel v q u' w') : Rel v q (u + u') (w + w') := fun k s s0 => by
  obtain ⟨X, a, b⟩ := h k (s / 2) (by positivity)
  obtain ⟨Y, c, d⟩ := h' k (s / 2) (by positivity)
  refine ⟨X + Y, ?_, ?_⟩
  · rw [map_add, add_sub_add_comm, map_add, Submodule.coe_add]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · rw [map_add, add_sub_add_comm, map_add, Submodule.coe_add]
    exact (norm_add_le _ _).trans_lt (by linarith)

omit [CompleteSpace H] in
theorem Rel.smul {u w : U.smooth} (h : Rel v q u w) (c : ℂ) : Rel v q (c • u) (c • w) := fun k s s0 => by
  obtain ⟨X, a, b⟩ := h k (s / (‖c‖ + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at a b
  refine ⟨c • X, ?_, ?_⟩
  · rw [map_smul, ← smul_sub, map_smul, Submodule.coe_smul, norm_smul]
    nlinarith [norm_nonneg (U.energy k (u - v X) : H)]
  · rw [map_smul, ← smul_sub, map_smul, Submodule.coe_smul, norm_smul]
    nlinarith [norm_nonneg (U.energy k (w - q X) : H)]

section
variable (sp : U.SpectrumIn forwardCone) {c : ℕ → ℝ} (c0 : ∀ k, 0 ≤ c k) {n : ℕ → ℕ}
  (bd : ∀ k X, ‖(U.energy k (q X) : H)‖ ≤ c k * ‖(U.energy (n k) (v X) : H)‖)
include sp c0 bd

theorem Rel.bound {u w : U.smooth} (h : Rel v q u w) (k : ℕ) : ‖(U.energy k w : H)‖ ≤ c k * ‖(U.energy (n k) u : H)‖ := by
  refine le_of_forall_pos_le_add fun s s0 => ?_
  obtain ⟨X, a, b⟩ := h (max k (n k)) (s / (c k + 1)) (by have := c0 k; positivity)
  have a := (energy_mono sp (le_max_right k (n k)) _).trans_lt a
  have b := (energy_mono sp (le_max_left k (n k)) _).trans_lt b
  have e1 : (U.energy k w : H) = U.energy k (w - q X) + U.energy k (q X) := by rw [← Submodule.coe_add, ← map_add, sub_add_cancel]
  have e2 : ‖(U.energy (n k) (v X) : H)‖ ≤ ‖(U.energy (n k) u : H)‖ + ‖(U.energy (n k) (u - v X) : H)‖ := by
    have : (U.energy (n k) (v X) : H) = U.energy (n k) u - U.energy (n k) (u - v X) := by
      rw [← Submodule.coe_sub, ← map_sub, sub_sub_cancel]
    rw [this]; exact norm_sub_le _ _
  have ck := c0 k
  rw [lt_div_iff₀ (by positivity)] at a b
  rw [e1]
  refine (norm_add_le _ _).trans ?_
  have := (bd k X).trans (mul_le_mul_of_nonneg_left e2 ck)
  nlinarith [norm_nonneg (U.energy (n k) (u - v X) : H), norm_nonneg (U.energy k (w - q X) : H)]

theorem Rel.unique {u w w' : U.smooth} (h : Rel v q u w) (h' : Rel v q u w') : w = w' := by
  have r := (h.add (h'.smul (-1))).bound sp c0 bd 0
  rw [neg_one_smul, neg_one_smul, add_neg_cancel, map_zero, Submodule.coe_zero, norm_zero, mul_zero, Point.energy_zero, ← sub_eq_add_neg] at r
  exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp r))

theorem Rel.exists (dense : ∀ (u : U.smooth) k, ∀ s > 0, ∃ X, ‖(U.energy k (u - v X) : H)‖ < s) (u : U.smooth) : ∃ w, Rel v q u w := by
  choose X hX using fun j : ℕ => dense u j ((1 / 2) ^ j) (by positivity)
  let w : ℕ → U.smooth := fun j => q (X (j + 1)) - q (X j)
  have small (k j : ℕ) (hj : n k ≤ j) : ‖(U.energy k (w j) : H)‖ ≤ c k * 2 * (1 / 2) ^ j := by
    have a1 := (energy_mono sp hj (u - v (X j))).trans_lt (hX j)
    have a2 := (energy_mono sp (hj.trans j.le_succ) (u - v (X (j + 1)))).trans_lt (hX (j + 1))
    have a3 : ((1 : ℝ) / 2) ^ (j + 1) ≤ (1 / 2) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) j.le_succ
    have e : w j = q (X (j + 1) - X j) := (map_sub _ _ _).symm
    rw [e, mul_assoc]
    refine (bd k _).trans (mul_le_mul_of_nonneg_left ?_ (c0 k))
    have : v (X (j + 1) - X j) = (u - v (X j)) - (u - v (X (j + 1))) := by rw [map_sub]; abel
    rw [this, map_sub, Submodule.coe_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add a1.le (a2.le.trans a3))
  have sm (k) : Summable fun j => ‖(U.energy k (w j) : H)‖ := by
    have g : Summable fun j : ℕ => c k * 2 * ((1 : ℝ) / 2) ^ j := summable_geometric_two.mul_left _
    refine (summable_nat_add_iff (n k)).mp (((summable_nat_add_iff (n k)).mpr g).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_)
    exact small k (j + n k) (Nat.le_add_left _ _)
  have s0 : Summable fun j => (w j : H) := Summable.of_norm (by simpa only [Point.energy_zero] using sm 0)
  let s : U.smooth := ⟨∑' j, (w j : H), mem_smooth sp w sm⟩
  refine ⟨q (X 0) + s, fun k r r0 => ?_⟩
  have tail (N : ℕ) : ‖(U.energy k (q (X 0) + s - q (X N)) : H)‖ ≤ ∑' j, ‖(U.energy k (w (j + N)) : H)‖ := by
    have sm' (k) : Summable fun j => ‖(U.energy k (w (j + N)) : H)‖ := (summable_nat_add_iff (f := fun j => ‖(U.energy k (w j) : H)‖) N).2 (sm k)
    refine le_trans (le_of_eq ?_) (energy_sum sp (fun j => w (j + N)) sm' k)
    congr 3
    refine Subtype.ext ?_
    have a := s0.sum_add_tsum_nat_add N
    have b : ∑ j ∈ Finset.range N, (w j : H) = q (X N) - q (X 0) := by
      have := Finset.sum_range_sub (fun j => (q (X j) : H)) N
      rw [← this]; exact Finset.sum_congr rfl fun j _ => rfl
    change (q (X 0) : H) + (∑' j, (w j : H)) - q (X N) = ∑' j, (w (j + N) : H)
    rw [← a, b]; abel
  have t : Tendsto (fun N => ∑' j, ‖(U.energy k (w (j + N)) : H)‖) atTop (𝓝 0) := tendsto_sum_nat_add fun j => ‖(U.energy k (w j) : H)‖
  have t2 : Tendsto (fun j : ℕ => ((1 : ℝ) / 2) ^ j) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, h1, h2, h3⟩ := ((t.eventually_lt_const r0).and ((t2.eventually_lt_const r0).and (eventually_ge_atTop k))).exists
  exact ⟨X N, ((energy_mono sp h3 _).trans_lt (hX N)).trans h2, (tail N).trans_lt h1⟩

/-- **The extension.** -/
theorem extend (dense : ∀ (u : U.smooth) k, ∀ s > 0, ∃ X, ‖(U.energy k (u - v X) : H)‖ < s) :
    ∃ Q : Module.End ℂ U.smooth, (∀ X, Q (v X) = q X) ∧ ∀ k u, ‖(U.energy k (Q u) : H)‖ ≤ c k * ‖(U.energy (n k) u : H)‖ := by
  choose Q hQ using fun u => Rel.exists sp c0 bd dense u
  refine ⟨{ toFun := Q, map_add' := fun u u' => ?_, map_smul' := fun a u => ?_ }, fun X => ?_, fun k u => (hQ u).bound sp c0 bd k⟩
  · exact (hQ _).unique sp c0 bd ((hQ u).add (hQ u'))
  · exact (hQ _).unique sp c0 bd ((hQ u).smul a)
  · exact (hQ _).unique sp c0 bd fun k s s0 => ⟨X, by simpa using s0, by simpa using s0⟩

end
end SectorCharge

import WardLib.Sl2Weight
import XuGap.SpinPowers

/-! # Highest weight vectors of polynomial representations of `SL(2,ℂ)` and the module they generate -/

noncomputable section

open Complex Matrix

namespace GoT.WardLib.Sl2

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : SL2 →* Module.End ℂ V} {W : Submodule ℂ V}
  [FiniteDimensional ℂ W]

/-- Highest weight `m`. -/
def Hw (σ : SL2 →* Module.End ℂ V) (m : ℕ) (w : V) : Prop := (∀ t, σ (up t) w = w) ∧ Wt σ m w

theorem exists_highest (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) (h0 : W ≠ ⊥) :
    ∃ (m : ℕ), ∃ w ∈ W, w ≠ 0 ∧ Hw σ m w := by
  obtain ⟨v, hv, v0⟩ := W.ne_bot_iff.mp h0
  obtain ⟨k0, hk0⟩ := exists_weight P hW hv v0
  obtain ⟨k, ⟨w, hw, w0, wt⟩, mx⟩ := Set.exists_max_image {k | ∃ w ∈ W, w ≠ 0 ∧ Wt σ k w} id
    (finite_weights W) ⟨k0, hk0⟩
  simp only [id] at mx
  have k1 : 0 ≤ k := by
    have := mx (-k) ⟨σ wl w, hW _ _ hw, fun h => w0 ?_, fun z => ?_⟩
    · omega
    · have := congrArg (σ wl⁻¹) h
      rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
    · rw [← Module.End.mul_apply, ← map_mul, dg_wl, map_mul, Module.End.mul_apply, wt, map_smul]
      simp
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k1
  refine ⟨m, w, hw, w0, ?_, wt⟩
  obtain ⟨s, Y, hY, e⟩ := taylor P hW hw up 1 !![0, 1; 0, 0] fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  have z0 : ∀ j ∈ s, j ≠ 0 → Y j = 0 := fun j hj j0 => by
    by_contra hn
    have := mx (m + 2 * j) ⟨Y j, hY j, hn, fun z => ?_⟩
    · omega
    · rw [← sub_eq_zero]
      have q : (((z ^ ((m : ℤ) + 2 * j) : ℂˣ) : ℂ)) = (z : ℂ) ^ (2 * j) * ((z ^ (m : ℤ) : ℂˣ) : ℂ) := by
        rw [_root_.zpow_add, Units.val_mul, mul_comm]; congr 1
      refine pow_zero' (s := s) (Y := fun j => σ (dg z) (Y j) - (((z ^ ((m : ℤ) + 2 * j) : ℂˣ) : ℂ)) • Y j)
        (fun t => ?_) j hj
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have a := congrArg (fun A => σ A w) (dg_up z t)
      simp only [map_mul, Module.End.mul_apply, wt z, map_smul, e, map_sum] at a
      rw [a, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, smul_smul]
      congr 1
      have q : (((z ^ ((m : ℤ) + 2 * j) : ℂˣ) : ℂ)) = (z : ℂ) ^ (2 * j) * ((z ^ (m : ℤ) : ℂˣ) : ℂ) := by
        rw [_root_.zpow_add, Units.val_mul, mul_comm]; congr 1
      rw [q, mul_pow, ← pow_mul]; ring
  intro t
  have c (t : ℂ) : σ (up t) w = ∑ j ∈ s, if j = 0 then Y 0 else 0 := by
    rw [e]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with h
    · simp [h]
    · rw [z0 j hj h, smul_zero]
  rw [c t, ← c 0, up_zero, map_one]; rfl

theorem highest_lo (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) {m : ℕ} {w : V} (hw : w ∈ W) (h : Hw σ m w) :
    ∃ X : Fin (m + 1) → V, (∀ i, X i ∈ W) ∧ ∀ t, σ (lo t) w = ∑ i, t ^ i.val • X i := by
  classical
  obtain ⟨s, X, hX, e⟩ := taylor P hW hw lo 1 !![0, 0; 1, 0] fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lo]
  obtain ⟨r, Z, hZ, f⟩ := taylor P hW (hW wl w hw) up 1 !![0, 1; 0, 0] fun t => by
    ext i j; fin_cases i <;> fin_cases j <;> simp [up]
  let X' : ℕ → V := fun k => if k ∈ s then X k else 0
  have big : ∀ k ∈ s, m < k → X k = 0 := by
    intro k hk hmk
    -- compare the expansions at `t` and at `1 / t`
    let A : ℤ → V := fun k => if k.toNat ∈ s ∧ 0 ≤ k then X k.toNat else 0
    let B : ℤ → V := fun k => if ((m : ℤ) - k).toNat ∈ r ∧ k ≤ m then Z ((m : ℤ) - k).toNat else 0
    let S := s.map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩
    let R := r.map ⟨fun j : ℕ => (m : ℤ) - j, fun a b h => by simpa using h⟩
    have key : ∀ t : ℂˣ, ∑ k ∈ S ∪ R, ((t ^ k : ℂˣ) : ℂ) • (A k - B k) = 0 := by
      intro t
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have a1 : ∑ k ∈ S ∪ R, ((t ^ k : ℂˣ) : ℂ) • A k = σ (lo t) w := by
        rw [e, ← Finset.sum_subset Finset.subset_union_left, Finset.sum_map]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp [A, hk]
        · intro k _ hk
          have : A k = 0 := if_neg fun h => hk (Finset.mem_map.mpr ⟨k.toNat, h.1, by simp [h.2]⟩)
          simp [this]
      have a2 : ∑ k ∈ S ∪ R, ((t ^ k : ℂˣ) : ℂ) • B k = σ (lo t) w := by
        rw [lo_eq, map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, h.1,
          ← Module.End.mul_apply (σ (dg _)), ← map_mul, dg_wl, map_mul, Module.End.mul_apply, inv_inv, h.2, map_smul,
          map_smul, f, ← Finset.sum_subset Finset.subset_union_right, Finset.sum_map, Finset.smul_sum]
        · refine Finset.sum_congr rfl fun k hk => ?_
          simp [B, hk, zpow_sub₀, smul_smul, div_eq_mul_inv]
        · intro k _ hk
          have : B k = 0 := if_neg fun h => hk (Finset.mem_map.mpr ⟨_, h.1, by
            simp only [Function.Embedding.coeFn_mk]; have := h.2; omega⟩)
          simp [this]
      rw [a1, a2]
    have := zpow_zero key k (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨k, hk, rfl⟩))
    have b0 : B k = 0 := if_neg fun h => by have := h.2; omega
    rw [b0, sub_zero] at this
    simpa [A, hk] using this
  refine ⟨fun i => X' i, fun i => ?_, fun t => ?_⟩
  · simp only [X']; split_ifs
    · exact hX _
    · exact W.zero_mem
  · rw [e, Fin.sum_univ_eq_sum_range (fun i => t ^ i • X' i)]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ ?_
    · intro k hk hn; rw [big k hk (by simpa using hn), smul_zero]
    · intro k _ hn; simp [X', hn]
    · intro k hk _; simp [X', hk]

/-- The orbit of a highest weight vector: `σ A w` is a form of degree `m` in the first column of `A`. -/
theorem highest_orbit (P : Poly σ) (hW : ∀ A, ∀ v ∈ W, σ A v ∈ W) {m : ℕ} {w : V} (hw : w ∈ W) (h : Hw σ m w) :
    ∃ X : Fin (m + 1) → V, (∀ i, X i ∈ W) ∧
      ∀ A : SL2, σ A w = ∑ i, XuGap.spinPower m (fun j => A.1 j 0) i • X i := by
  obtain ⟨X, hX, e⟩ := highest_lo P hW hw h
  refine ⟨X, hX, ?_⟩
  have gen : ∀ (A : SL2), A.1 0 0 ≠ 0 → σ A w = ∑ i, XuGap.spinPower m (fun j => A.1 j 0) i • X i := by
    intro A a0
    have := congrArg (fun A => σ A w) (split A (Units.mk0 _ a0) rfl)
    simp only [map_mul, Module.End.mul_apply, h.1, h.2 _, map_smul, e] at this
    rw [this, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1
    have hi : i.val ≤ m := by omega
    simp only [XuGap.spinPower, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ a0),
      mul_right_comm, ← pow_add, Nat.sub_add_cancel hi]
  intro A
  by_cases a0 : A.1 0 0 = 0
  swap
  · exact gen A a0
  rw [← sub_eq_zero]
  refine dual_zero fun ℓ => ?_
  rw [map_sub, sub_eq_zero]
  have c0 : A.1 1 0 ≠ 0 := fun h => by
    have := A.2; rw [Matrix.det_fin_two, a0, h] at this; simp at this
  obtain ⟨p, hp⟩ := P w ℓ
  have c1 : Continuous fun t : ℂ => ℓ (σ (up t * A) w) := by
    simp only [hp]
    refine (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => ?_)
    obtain ⟨i, j⟩ := i
    fin_cases i <;> simp [up, Matrix.mul_apply, Fin.sum_univ_two] <;> fun_prop
  have c2 : Continuous fun t : ℂ => ℓ (∑ i, XuGap.spinPower m (fun j => (up t * A).1 j 0) i • X i) := by
    simp only [map_sum, map_smul, smul_eq_mul, XuGap.spinPower]
    refine continuous_finsetSum _ fun i _ => ?_
    simp only [up, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_mul]
    simp; fun_prop
  have := Continuous.ext_on (dense_compl_singleton (0:ℂ)) c1 c2 fun t ht => by
    have ht' : t ≠ 0 := ht
    exact congrArg ℓ (gen _ (by simp [up, Matrix.mul_apply, Fin.sum_univ_two, a0, c0, ht']))
  have := congrFun this 0
  simpa only [up_zero, one_mul] using this

/-- The coefficients of an orbit form are determined by it. -/
theorem power_zero {m : ℕ} {Y : Fin (m + 1) → V}
    (h : ∀ A : SL2, ∑ i, XuGap.spinPower m (fun j => A.1 j 0) i • Y i = 0) (i) : Y i = 0 := by
  have := pow_zero' (s := Finset.range (m + 1)) (Y := fun k => if h : k < m + 1 then Y ⟨k, h⟩ else 0) (fun z => ?_) i
    (Finset.mem_range.mpr i.isLt)
  · simpa only [dif_pos i.isLt] using this
  · refine Eq.trans ?_ (h (lo z))
    rw [← Fin.sum_univ_eq_sum_range (fun k => (z:ℂ) ^ k • if h : k < m + 1 then Y ⟨k, h⟩ else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dif_pos i.isLt]
    simp [XuGap.spinPower, lo]

/-- Vectors of the distinct weights `m - 2 i` are independent. -/
theorem weight_sep {m : ℕ} {Z : Fin (m + 1) → V}
    (e : ∀ z i, σ (dg z) (Z i) = ((z ^ ((m : ℤ) - 2 * i.val) : ℂˣ) : ℂ) • Z i) (h : ∑ i, Z i = 0) (i) : Z i = 0 := by
  have := zpow_zero (s := Finset.univ.map ⟨fun i : Fin (m + 1) => (m : ℤ) - 2 * i.val, fun a b h => by
      simp only at h; exact Fin.ext (by omega)⟩)
    (Y := fun k => ∑ i : Fin (m + 1), if (m : ℤ) - 2 * i.val = k then Z i else 0) (fun z => ?_) ((m : ℤ) - 2 * i.val)
    (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · refine Eq.trans (Eq.symm ?_) this
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans (if_pos rfl)
    exact if_neg fun h => hj (Fin.ext (by omega))
  · rw [Finset.sum_map]
    have a := congrArg (σ (dg z)) h
    rw [map_sum, map_zero] at a
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) a
    rw [e]
    congr 1
    refine (Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)).trans (if_pos rfl)
    exact if_neg fun h => hj (Fin.ext (by simp only [Function.Embedding.coeFn_mk] at h; omega))

section Orbit

variable {m : ℕ} {w : V} {X : Fin (m + 1) → V}
  (e : ∀ A : SL2, σ A w = ∑ i, XuGap.spinPower m (fun j => A.1 j 0) i • X i)

include e

theorem orbit_weight (z : ℂˣ) (i) : σ (dg z) (X i) = ((z ^ ((m : ℤ) - 2 * i.val) : ℂˣ) : ℂ) • X i := by
  rw [← sub_eq_zero]
  refine power_zero (Y := fun i => σ (dg z) (X i) - ((z ^ ((m : ℤ) - 2 * i.val) : ℂˣ) : ℂ) • X i) (fun A => ?_) i
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  have a : σ (dg z * A) w = σ (dg z) (σ A w) := by rw [map_mul]; rfl
  rw [e, e A, map_sum] at a
  simp only [map_smul] at a
  rw [← a]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1
  have hi : i.val ≤ m := by omega
  have q : ((z ^ ((m : ℤ) - 2 * i.val) : ℂˣ) : ℂ) = (z : ℂ) ^ (m - i.val) * ((z⁻¹ : ℂˣ) : ℂ) ^ i.val := by
    rw [show ((m : ℤ) - 2 * i.val) = ((m - i.val : ℕ) : ℤ) + -(i.val : ℤ) by omega, _root_.zpow_add]
    simp
  rw [q]
  simp [XuGap.spinPower, dg, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem orbit_sep {x : Fin (m + 1) → ℂ} (h : ∑ i, x i • X i = 0) (i) : x i • X i = 0 :=
  weight_sep (σ := σ) (Z := fun i => x i • X i) (fun z i => by rw [map_smul, orbit_weight e, smul_comm]) h i

theorem orbit_zero : X 0 = w := by
  have := e 1
  rw [map_one, Module.End.one_apply, Finset.sum_eq_single 0] at this
  · rw [this]; simp [XuGap.spinPower]
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [XuGap.spinPower, this]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem orbit_ne (w0 : w ≠ 0) (k) : X k ≠ 0 := by
  intro hk
  -- the coefficient of `t ^ k` in `σ (up 1 * lo t) w`
  have c : ∑ i : Fin (m + 1), (((1 + Polynomial.X) ^ (m - i.val) * Polynomial.X ^ i.val : Polynomial ℂ).coeff k) • X i = 0 := by
    refine dual_zero fun ℓ => ?_
    have pe : (∑ i : Fin (m + 1), Polynomial.C (ℓ (X i)) * ((1 + Polynomial.X) ^ (m - i.val) * Polynomial.X ^ i.val)) =
        ∑ i : Fin (m + 1), Polynomial.C (ℓ (σ (up 1) (X i))) * (Polynomial.X ^ i.val : Polynomial ℂ) := by
      refine Polynomial.funext fun t => ?_
      have a : σ (up 1 * lo t) w = σ (up 1) (σ (lo t) w) := by rw [map_mul]; rfl
      rw [e, e (lo t), map_sum] at a
      have := congrArg ℓ a
      simp only [map_sum, map_smul, smul_eq_mul] at this
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
      convert this using 2 with i _ i _
      · simp [XuGap.spinPower, up, lo, Matrix.mul_apply, Fin.sum_univ_two]; ring
      · simp [XuGap.spinPower, lo]; ring
    have := congrArg (fun p => Polynomial.coeff p k.val) pe
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at this
    rw [Finset.sum_eq_single (s := Finset.univ) (f := fun i : Fin (m + 1) => ℓ (σ (up 1) (X i)) * if k.val = i.val then 1 else 0) k] at this
    · rw [hk, map_zero, map_zero, zero_mul] at this
      rw [map_sum, ← this]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    · intro j _ hj; rw [if_neg fun h => hj (Fin.ext h.symm), mul_zero]
    · simp
  have := orbit_sep e c 0
  rw [orbit_zero e, smul_eq_zero] at this
  refine this.resolve_right w0 |> fun h => ?_
  simp only [Fin.val_zero, pow_zero, mul_one, Nat.sub_zero, Polynomial.coeff_one_add_X_pow] at h
  exact (Nat.choose_pos (by omega : k.val ≤ m)).ne' (by exact_mod_cast h)

end Orbit

end GoT.WardLib.Sl2

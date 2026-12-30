import Recon.Proof.TableTools

/-!
# The finite search in the tables

`tys W`: the good types of weight at most `W ≤ 7` as numbers. `L2`, `L3`: the pairs and triples with given weights, in increasing order, without the
contractions that vanish because of two equal letters. `table_rw`, `table_lw`: a field of weight at most `10` is in a submodule that contains the
contractions of these lists. The lists are computed by the kernel.
-/

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tab

/-- A type as numbers: `(t, a, b, i, j)`. -/
abbrev Nu : Type := Fin 4 × ℕ × ℕ × ℕ × ℕ
instance : DecidableEq Nu := instDecidableEqProd
instance : DecidableEq (Nu × Nu) := instDecidableEqProd
instance : DecidableEq (Nu × Nu × Nu) := instDecidableEqProd
abbrev Nu.ty (x : Nu) : Ty := Tab.ty x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
def Nu.wt (x : Nu) : ℕ := x.2.1 + x.2.2.1 + (x.2.2.2.1 + x.2.2.2.2) + 2
def Nu.lw (x : Nu) : ℤ := (x.2.2.1 : ℤ) - x.2.1
def Nu.rw (x : Nu) : ℤ := (x.2.2.2.2 : ℤ) - x.2.2.2.1
/-- A number for the order. -/
def Nu.key (x : Nu) : ℕ := (((x.1 * 10 + x.2.1) * 10 + x.2.2.1) * 10 + x.2.2.2.1) * 10 + x.2.2.2.2

/-- The degrees in `μ` and `μ̄` of the letters. -/
def deg (t : Fin 4) (n : ℕ) : ℕ × ℕ := ![(n + 1, n), (n, n + 1), (n + 2, n), (n, n + 2)] t
def gen (t : Fin 4) (n : ℕ) : List Nu :=
  (List.range ((deg t n).1 + 1)).flatMap fun a => (List.range ((deg t n).2 + 1)).map fun i => (t, a, (deg t n).1 - a, i, (deg t n).2 - i)
def tys (W : ℕ) : List Nu := ([0, 1, 2, 3].flatMap fun t => (List.range 3).flatMap fun n => gen t n).filter fun x => x.wt ≤ W

theorem mem_tys {W : ℕ} (hW : W ≤ 7) {t : Ty} (h : t.Good) (w : t.wt ≤ W) : ∃ x ∈ tys W, t = x.ty := by
  obtain ⟨t, a, b⟩ := t
  rw [Ty.good_iff] at h
  rw [Ty.wt_eq] at w
  have ea (a : Fin 2 → ℕ) : a = ![a 0, a 1] := by ext i; fin_cases i <;> rfl
  refine ⟨(t, a 0, a 1, b 0, b 1), ?_, by rw [Nu.ty, Tab.ty]; exact Prod.ext rfl (Prod.ext (ea a) (ea b))⟩
  refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨t, by fin_cases t <;> simp, ?_⟩, by simpa [Nu.wt] using w⟩
  dsimp only at h w
  obtain ⟨n, h₁, h₂⟩ : ∃ n, a 0 + a 1 = (deg t n).1 ∧ b 0 + b 1 = (deg t n).2 := by
    fin_cases t
    · exact ⟨b 0 + b 1, by simp at h ⊢; simp [deg]; omega, rfl⟩
    · exact ⟨a 0 + a 1, rfl, by simp at h ⊢; simp [deg]; omega⟩
    · exact ⟨b 0 + b 1, by simp at h ⊢; simp [deg]; omega, rfl⟩
    · exact ⟨a 0 + a 1, rfl, by simp at h ⊢; simp [deg]; omega⟩
  have hn : n < 3 := by fin_cases t <;> simp [deg] at h₁ h₂ <;> omega
  refine List.mem_flatMap.2 ⟨n, List.mem_range.2 hn,
      List.mem_flatMap.2 ⟨a 0, List.mem_range.2 (by omega), List.mem_map.2 ⟨b 0, List.mem_range.2 (by omega), ?_⟩⟩⟩
  rw [← h₁, ← h₂]; simp

/-- The pairs of the table: weight at most `N`, dotted weight `r`, a condition `P` for the undotted weight. -/
def L2 (N : ℕ) (r : ℤ) (P : ℤ → Bool) : List (Nu × Nu) :=
  (tys (N - 3)).flatMap fun x => ((tys (N - 3)).filter fun y =>
    decide (x.wt + y.wt ≤ N) && decide (x.rw + y.rw = r) && P (x.lw + y.lw) && (decide (x.key < y.key) || decide (x = y ∧ 2 ≤ x.1))).map (x, ·)
def L3 (N : ℕ) (r : ℤ) (P : ℤ → Bool) : List (Nu × Nu × Nu) :=
  (tys (N - 6)).flatMap fun x => (tys (N - 6)).flatMap fun y => ((tys (N - 6)).filter fun z =>
    decide (x.wt + y.wt + z.wt ≤ N) && decide (x.rw + y.rw + z.rw = r) && P (x.lw + y.lw + z.lw) &&
      (decide (x.key < y.key) || decide (x = y ∧ x.1 < 2)) && (decide (y.key < z.key) || decide (y = z ∧ y.1 < 2))).map fun z => (x, y, z)

theorem tys_wt {W : ℕ} {x : Nu} (h : x ∈ tys W) : x.wt ≤ W := by simpa using (List.mem_filter.1 h).2
theorem key_inj {W : ℕ} (hW : W ≤ 7) {x y : Nu} (hx : x ∈ tys W) (hy : y ∈ tys W) (h : x.key = y.key) : x = y := by
  have a := tys_wt hx
  have b := tys_wt hy
  obtain ⟨x₁, x₂, x₃, x₄, x₅⟩ := x
  obtain ⟨y₁, y₂, y₃, y₄, y₅⟩ := y
  simp only [Nu.wt, Nu.key] at a b h
  have d {m n i j : ℕ} (hi : i < 10) (hj : j < 10) (e : m * 10 + i = n * 10 + j) : m = n ∧ i = j := by omega
  obtain ⟨h, e₅⟩ := d (by omega) (by omega) h
  obtain ⟨h, e₄⟩ := d (by omega) (by omega) h
  obtain ⟨h, e₃⟩ := d (by omega) (by omega) h
  obtain ⟨h, e₂⟩ := d (by omega) (by omega) h
  rw [Fin.ext h, e₂, e₃, e₄, e₅]

theorem mem_L2 {N : ℕ} {r : ℤ} {P : ℤ → Bool} {x y : Nu} (hx : x ∈ tys (N - 3)) (hy : y ∈ tys (N - 3)) (w : x.wt + y.wt ≤ N) (hr : x.rw + y.rw = r)
    (hP : P (x.lw + y.lw) = true) (k : x.key < y.key ∨ x = y ∧ 2 ≤ x.1) : (x, y) ∈ L2 N r P :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy,
      by simp only [w, hr, hP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; tauto⟩, rfl⟩⟩
theorem mem_L3 {N : ℕ} {r : ℤ} {P : ℤ → Bool} {x y z : Nu} (hx : x ∈ tys (N - 6)) (hy : y ∈ tys (N - 6)) (hz : z ∈ tys (N - 6))
    (w : x.wt + y.wt + z.wt ≤ N) (hr : x.rw + y.rw + z.rw = r) (hP : P (x.lw + y.lw + z.lw) = true) (k : x.key < y.key ∨ x = y ∧ x.1 < 2)
    (k' : y.key < z.key ∨ y = z ∧ y.1 < 2) : (x, y, z) ∈ L3 N r P :=
  List.mem_flatMap.2 ⟨x, hx, List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨z, List.mem_filter.2 ⟨hz, by
    simp only [w, hr, hP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; tauto⟩, rfl⟩⟩⟩

section
variable {N : ℕ} {r : ℤ} {P : ℤ → Bool} {M : Submodule ℂ Alg}

theorem two_mem (hN : N ≤ 10) (h₂ : ∀ p ∈ L2 N r P, two p.1.ty p.2.ty ∈ M) {s t : Ty} (hs : s.Good) (ht : t.Good) (w : s.wt + t.wt ≤ N)
    (hr : s.rw + t.rw = r) (hP : P (s.lw + t.lw) = true) : two s t ∈ M := by
  have a : 3 ≤ s.wt := good_wt hs
  have b : 3 ≤ t.wt := good_wt ht
  obtain ⟨x, hx, rfl⟩ := mem_tys (W := N - 3) (by omega) hs (by omega)
  obtain ⟨y, hy, rfl⟩ := mem_tys (W := N - 3) (by omega) ht (by omega)
  rw [ty_wt, ty_wt] at w
  rcases lt_trichotomy x.key y.key with k | k | k
  · exact h₂ (x, y) (mem_L2 hx hy w hr hP (.inl k))
  · obtain rfl := key_inj (by omega) hx hy k
    by_cases o : 2 ≤ x.1
    · exact h₂ (x, x) (mem_L2 hx hx w hr hP (.inr ⟨rfl, o⟩))
    · rw [two_eq, tw_same _ _ (not_le.1 o)]; exact zero_mem _
  · rw [two_eq, tw_swap, ← two_eq]
    exact M.smul_mem _ (h₂ (y, x) (mem_L2 hy hx (by rw [add_comm]; exact w) (by rw [add_comm]; exact hr) (by rw [add_comm]; exact hP) (.inl k)))

theorem three_sorted (hN : N ≤ 10) (h₃ : ∀ p ∈ L3 N r P, three p.1.ty p.2.1.ty p.2.2.ty ∈ M)
    {x y z : Nu} (hx : x ∈ tys (N - 6)) (hy : y ∈ tys (N - 6))
    (hz : z ∈ tys (N - 6)) (w : x.wt + y.wt + z.wt ≤ N) (hr : x.rw + y.rw + z.rw = r) (hP : P (x.lw + y.lw + z.lw) = true)
    (k : x.key ≤ y.key) (k' : y.key ≤ z.key) : three x.ty y.ty z.ty ∈ M := by
  by_cases a : x = y ∧ 2 ≤ x.1
  · rw [← a.1, three_eq, th_same₁ _ _ _ _ a.2]; exact zero_mem _
  by_cases b : y = z ∧ 2 ≤ y.1
  · rw [← b.1, three_eq, th_same₂ _ _ _ _ b.2]; exact zero_mem _
  refine h₃ (x, y, z) (mem_L3 hx hy hz w hr hP ?_ ?_)
  · rcases k.lt_or_eq with k | k
    · exact .inl k
    · have e := key_inj (by omega) hx hy k
      exact .inr ⟨e, not_le.1 fun o => a ⟨e, o⟩⟩
  · rcases k'.lt_or_eq with k | k
    · exact .inl k
    · have e := key_inj (by omega) hy hz k
      exact .inr ⟨e, not_le.1 fun o => b ⟨e, o⟩⟩

theorem swap₁ {s t u : Ty} (h : three s t u ∈ M) : three t s u ∈ M := by rw [three_eq, th_swap₁, ← three_eq]; exact M.smul_mem _ h
theorem swap₂ {s t u : Ty} (h : three s t u ∈ M) : three s u t ∈ M := by rw [three_eq, th_swap₂, ← three_eq]; exact M.smul_mem _ h

theorem three_mem (hN : N ≤ 10) (h₃ : ∀ p ∈ L3 N r P, three p.1.ty p.2.1.ty p.2.2.ty ∈ M) {s t u : Ty} (hs : s.Good) (ht : t.Good) (hu : u.Good)
    (w : s.wt + t.wt + u.wt ≤ N) (hr : s.rw + t.rw + u.rw = r) (hP : P (s.lw + t.lw + u.lw) = true) : three s t u ∈ M := by
  have a : 3 ≤ s.wt := good_wt hs
  have b : 3 ≤ t.wt := good_wt ht
  have c : 3 ≤ u.wt := good_wt hu
  obtain ⟨x, hx, rfl⟩ := mem_tys (W := N - 6) (by omega) hs (by omega)
  obtain ⟨y, hy, rfl⟩ := mem_tys (W := N - 6) (by omega) ht (by omega)
  obtain ⟨z, hz, rfl⟩ := mem_tys (W := N - 6) (by omega) hu (by omega)
  rw [ty_wt, ty_wt, ty_wt] at w
  change x.wt + y.wt + z.wt ≤ N at w
  change x.rw + y.rw + z.rw = r at hr
  change P (x.lw + y.lw + z.lw) = true at hP
  have e₁ : x.lw + y.lw + z.lw = x.lw + z.lw + y.lw := by ring
  have e₂ : x.lw + y.lw + z.lw = y.lw + x.lw + z.lw := by ring
  have e₃ : x.lw + y.lw + z.lw = y.lw + z.lw + x.lw := by ring
  have e₄ : x.lw + y.lw + z.lw = z.lw + x.lw + y.lw := by ring
  have e₅ : x.lw + y.lw + z.lw = z.lw + y.lw + x.lw := by ring
  rcases le_total x.key y.key with k₁ | k₁ <;> rcases le_total y.key z.key with k₂ | k₂ <;> rcases le_total x.key z.key with k₃ | k₃
  · exact three_sorted hN h₃ hx hy hz w hr hP k₁ k₂
  · exact three_sorted hN h₃ hx hy hz w hr hP k₁ k₂
  · exact swap₂ (three_sorted hN h₃ hx hz hy (by omega) (by omega) (e₁ ▸ hP) k₃ k₂)
  · exact swap₂ (swap₁ (three_sorted hN h₃ hz hx hy (by omega) (by omega) (e₄ ▸ hP) k₃ k₁))
  · exact swap₁ (three_sorted hN h₃ hy hx hz (by omega) (by omega) (e₂ ▸ hP) k₁ k₃)
  · exact swap₁ (swap₂ (three_sorted hN h₃ hy hz hx (by omega) (by omega) (e₃ ▸ hP) k₂ k₃))
  · exact swap₁ (swap₂ (swap₁ (three_sorted hN h₃ hz hy hx (by omega) (by omega) (e₅ ▸ hP) k₂ k₁)))
  · exact swap₁ (swap₂ (swap₁ (three_sorted hN h₃ hz hy hx (by omega) (by omega) (e₅ ▸ hP) k₂ k₁)))

/-- **The table for a dotted weight.** -/
theorem table_rw (so : Sorted) (hN : N ≤ 10) {x : Alg} (h : x ∈ Low N) (hr : RW r x) (h₂ : ∀ p ∈ L2 N r fun _ => true, two p.1.ty p.2.ty ∈ M)
    (h₃ : ∀ p ∈ L3 N r fun _ => true, three p.1.ty p.2.1.ty p.2.2.ty ∈ M) : x ∈ M :=
  cn_ind (sorted_rw so (by omega) h hr) (fun _ _ ⟨a, b, w, k⟩ => two_mem hN h₂ a b w k rfl) fun _ _ _ ⟨a, b, c, w, k⟩ => three_mem hN h₃ a b c w k rfl

/-- **The table for both weights.** -/
theorem table_lw (so : Sorted) (hN : N ≤ 10) {l : ℤ} {x : Alg} (h : x ∈ Low N) (hr : RW r x) (hl : LW l x)
    (h₂ : ∀ p ∈ L2 N r (· == l), two p.1.ty p.2.ty ∈ M) (h₃ : ∀ p ∈ L3 N r (· == l), three p.1.ty p.2.1.ty p.2.2.ty ∈ M) : x ∈ M :=
  cn_ind (sorted_lw so (by omega) h hr hl) (fun _ _ ⟨a, b, w, k, k'⟩ => two_mem hN h₂ a b w k (by simpa using k'))
    fun _ _ _ ⟨a, b, c, w, k, k'⟩ => three_mem hN h₃ a b c w k (by simpa using k')
end

/-! ## The maps on the contractions of a list -/

theorem two_nu (x y : Nu) : two x.ty y.ty = tw x.1 y.1 (mo x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (mo y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) := two_ty ..
theorem three_nu (x y z : Nu) : three x.ty y.ty z.ty = th x.1 y.1 z.1 (mo x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) (mo y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2)
    (mo z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := three_ty ..

variable (t : Fin 4) (a b i j : ℕ)
theorem rd_mo : rd t (mo a b i j) = if (t = 0 ∨ t = 3) ∧ i = 0 then mo a b i j else 0 := by
  rw [rd]
  by_cases h : t = 0 ∨ t = 3
  · simp only [h, if_true, true_and, mo, map_mul, map_pow, r0_μ, r0_μb0, r0_μb1]
    by_cases e : i = 0 <;> simp [e]
  · simp [h]
theorem rd0 : rd 0 (mo a b 0 j) = mo a b 0 j := by rw [rd_mo, if_pos ⟨.inl rfl, rfl⟩]
theorem rd0' : rd 0 (mo a b 1 j) = 0 := by rw [rd_mo, if_neg (by simp)]
theorem rd1 : rd 1 (mo a b i j) = 0 := by rw [rd_mo, if_neg (by simp)]
theorem rd2 : rd 2 (mo a b i j) = 0 := by rw [rd_mo, if_neg fun h => absurd h.1 (by decide)]
theorem rd3 : rd 3 (mo a b 0 j) = mo a b 0 j := by rw [rd_mo, if_pos ⟨.inr rfl, rfl⟩]
theorem rd3' : rd 3 (mo a b 1 j) = 0 := by rw [rd_mo, if_neg (by simp)]
theorem th_zero₁ (s t u q r) : th s t u 0 q r = 0 := by simp [th]
theorem th_zero₂ (s t u p r) : th s t u p 0 r = 0 := by simp [th]
theorem th_zero₃ (s t u p q) : th s t u p q 0 = 0 := by simp [th]

theorem rS_wl_mo : rS (Sl2.wl, 1) (mo a b i j) = (-1 : ℂ) ^ b • mo b a i j := by
  have h0 : rS (Sl2.wl, 1) (μ 0) = μ 1 := by simp [rS_μ, Sl2.wl, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h1 : rS (Sl2.wl, 1) (μ 1) = (-1 : ℂ) • μ 0 := by
    simp [rS_μ, Sl2.wl, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [mo, map_mul, map_pow, h0, h1, rS_μb_left, _root_.smul_pow, mul_smul_comm, smul_mul_assoc]
  rw [mul_comm (μ 1 ^ a)]
theorem rS_up_mo (s : ℂ) : rS (1, Sl2.up s) (mo a b i j) = μ 0 ^ a * μ 1 ^ b * ((μb 0 - s • μb 1) ^ i * μb 1 ^ j) := by
  have h0 : rS (1, Sl2.up s) (μb 0) = μb 0 - s • μb 1 := by
    simp [rS_μb, Sl2.up, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sub_eq_add_neg]
  have h1 : rS (1, Sl2.up s) (μb 1) = μb 1 := by simp [rS_μb, Sl2.up, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [mo, map_mul, map_pow, h0, h1, rS_μ_right]
theorem rS_lo_mo (s : ℂ) : rS (Sl2.lo s, 1) (mo a b i j) = μ 0 ^ a * (μ 1 - s • μ 0) ^ b * (μb 0 ^ i * μb 1 ^ j) := by
  have h0 : rS (Sl2.lo s, 1) (μ 0) = μ 0 := by simp [rS_μ, Sl2.lo, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have h1 : rS (Sl2.lo s, 1) (μ 1) = μ 1 - s • μ 0 := by
    simp [rS_μ, Sl2.lo, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sub_eq_neg_add]
  simp only [mo, map_mul, map_pow, h0, h1, rS_μb_left]

theorem Qb_lt (h : t = 0 ∨ t = 3) (c p) : Qb 0 (lt t c p) = 0 := by
  rcases h with rfl | rfl
  exacts [Qb_lam 0 c p, Qb_Fbar 0 c p]
/-- Contractions of `λ` and `F̄` are closed. -/
theorem Qb_tw {s t : Fin 4} (hs : s = 0 ∨ s = 3) (ht : t = 0 ∨ t = 3) (p q) : Qb 0 (tw s t p q) = 0 := by
  simp only [tw, map_sum, Qb_mul, Qb_lt _ hs, Qb_lt _ ht, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]

/-- The average over the Weyl element of the undotted rotations. -/
noncomputable def av : Module.End ℂ Alg := (2 : ℂ)⁻¹ • (.id + (rotA (Sl2.wl, 1)).toLinearMap)
theorem av_inv {x : Alg} (h : LInv x) : av x = x := by
  rw [av, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, h, ← two_smul ℂ x, inv_smul_smul₀ two_ne_zero]
theorem av_tw (s t p q) : av (tw s t p q) = (2 : ℂ)⁻¹ • (tw s t p q + tw s t (rS (Sl2.wl, 1) p) (rS (Sl2.wl, 1) q)) := by
  rw [av, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply, rotA_tw]

end Recon.Free.Tab

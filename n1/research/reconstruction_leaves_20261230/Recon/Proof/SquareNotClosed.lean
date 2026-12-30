import Recon.Compose.Square
import Recon.Proof.FreeFacts
import Recon.Proof.AnomalyShell

/-!
# The leaf `SquareNotClosed` for the free multiplet

`AnomalyFacts freeM` from the tables of the fields of low dimension and the shell of `Proof/AnomalyShell.lean`.
A proof of `ShortDistanceFrame` must not use the curl identity: `SquareNotClosed` is a premise of it.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free.Tab

theorem an_a : L2 6 3 (fun _ => true) = [] := by decide +kernel
theorem an_b : L3 6 3 (fun _ => true) = [] := by decide +kernel
theorem an_c : L2 6 2 (fun _ => true) = [] := by decide +kernel
theorem an_d : L3 6 2 (fun _ => true) = [] := by decide +kernel
theorem an_e : L2 7 1 (· == 1) = [((0, 0, 1, 0, 0), 1, 0, 0, 0, 1)] := by decide +kernel
theorem an_f : L3 7 1 (· == 1) = [] := by decide +kernel
theorem an_g : L2 7 0 (· == 1) = [((0, 0, 1, 0, 0), 2, 1, 1, 0, 0), ((0, 0, 1, 0, 0), 3, 0, 0, 1, 1), ((0, 1, 0, 0, 0), 2, 0, 2, 0, 0)] := by
  decide +kernel
theorem an_h : L3 7 0 (· == 1) = [] := by decide +kernel
theorem an_i : L2 8 1 (· == 1) = [((0, 0, 1, 0, 0), 0, 1, 1, 0, 1), ((0, 0, 1, 0, 0), 1, 0, 0, 0, 1), ((0, 0, 2, 0, 1), 0, 1, 0, 0, 0),
    ((1, 0, 0, 0, 1), 1, 0, 1, 1, 1), ((1, 0, 0, 1, 0), 1, 0, 1, 0, 2)] := by decide +kernel
theorem an_j : L3 8 1 (· == 1) = [] := by decide +kernel
theorem an_k : L2 7 2 (fun _ => true) = [((0, 0, 1, 0, 0), 3, 0, 0, 0, 2), ((0, 1, 0, 0, 0), 3, 0, 0, 0, 2)] := by decide +kernel
theorem an_l : L3 7 2 (fun _ => true) = [] := by decide +kernel
theorem an_m : L2 8 4 (fun _ => true) = [((3, 0, 0, 0, 2), 3, 0, 0, 0, 2)] := by decide +kernel
theorem an_n : L3 8 4 (fun _ => true) = [] := by decide +kernel

theorem Qb_two (p q) : Qb 1 (tw 0 2 p q) = -tw 0 0 p (μb 1 * q) := by
  simp only [tw, lt0, lt2, map_sum, Qb_mul, Qb_lam, Qb_Ff, par_lam, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ => by noncomm_ring
theorem Qb_three (p q) : Qb 1 (tw 0 3 p q) = 0 := by simp [tw, lt0, lt3, Qb_mul]

theorem rS_up (t : ℂ) : rS (Sl2.up t, 1) (μ 0) = μ 0 - t • μ 1 ∧ rS (Sl2.up t, 1) (μ 1) = μ 1 ∧ ∀ α, rS (Sl2.up t, 1) (μb α) = μb α := by
  refine ⟨?_, ?_, rS_μb_left _⟩ <;>
    simp [rS_μ, Sl2.up, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sub_eq_add_neg]
theorem rS_wr : rS (1, Sl2.wl) (μb 0) = μb 1 ∧ rS (1, Sl2.wl) (μb 1) = -μb 0 ∧ ∀ α, rS (1, Sl2.wl) (μ α) = μ α := by
  refine ⟨?_, ?_, rS_μ_right _⟩ <;>
    simp [rS_μb, Sl2.wl, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
theorem rS_dr (w : ℂˣ) : rS (1, Sl2.dg w) (μb 1) = (w : ℂ) • μb 1 := by
  simp [rS_μb, Sl2.dg, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

variable (so : Sorted) (ho : Homotopy) (gr : Grade) (co : Colour) (we : Weight)

include gr co in
theorem rw_of {N : ℕ} {v : E N} {r : ℤ} (h : ∀ z : ℂˣ, rt N (1, Sl2.dg z) v = ((z ^ r : ℂˣ) : ℂ) • v) : RW r (inc N v) := fun z => by
  rw [← inc_rot gr co, h, map_smul]
include gr co in
theorem lw_of {N : ℕ} {v : E N} {r : ℤ} (h : ∀ z : ℂˣ, rt N (Sl2.dg z, 1) v = ((z ^ r : ℂˣ) : ℂ) • v) : LW r (inc N v) := fun z => by
  rw [← inc_rot gr co, h, map_smul]

include so gr co in
theorem an_three (v : E 6) (h : ∀ z : ℂˣ, rt 6 (1, Sl2.dg z) v = (z : ℂ) ^ 3 • v) : v = 0 := by
  have r : RW 3 (inc 6 v) := rw_of gr co fun z => by rw [h]; norm_cast
  refine inc_inj ?_
  rw [map_zero, ← Submodule.mem_bot ℂ]
  exact table_rw so (by norm_num) (inc_low v) r (by rw [an_a]; simp) (by rw [an_b]; simp)

include so ho gr co we in
theorem an_low (v : E 7) (l : ∀ z : ℂˣ, rt 7 (Sl2.dg z, 1) v = (z : ℂ) • v) (r : ∀ z : ℂˣ, rt 7 (1, Sl2.dg z) v = (z : ℂ) • v)
    (h : dq 7 0 v = 0) : v = 0 := by
  have L : LW 1 (inc 7 v) := lw_of gr co fun z => by rw [l, zpow_one]
  have R : RW 1 (inc 7 v) := rw_of gr co fun z => by rw [r, zpow_one]
  obtain ⟨T, hT, hr, e⟩ := closed_weight ho gr co we (N := 6) (inc_low v) R (by rw [← inc_dq gr co, h, map_zero])
  have T0 : T = 0 := by
    rw [← Submodule.mem_bot ℂ]
    exact table_rw so (by norm_num) hT hr (by rw [show (1 + 1 : ℤ) = 2 from rfl, an_c]; simp) (by rw [show (1 + 1 : ℤ) = 2 from rfl, an_d]; simp)
  have k : inc 7 v ∈ LinearMap.ker red.toLinearMap := by
    refine table_lw so (by norm_num) (inc_low v) R L ?_ (by rw [an_f]; simp)
    rw [an_e]
    simp only [List.forall_mem_cons, two_nu, LinearMap.mem_ker, AlgHom.toLinearMap_apply, red_tw, rd0, rd0', rd1, rd2, rd3, rd3', tw_zero₂]
    simp
  refine inc_inj ?_
  rw [e, T0, map_zero, map_zero, add_zero]; exact k

include so gr co in
theorem an_live (v : E 7) (i : ∀ B, rt 7 (1, B) v = v) (l : ∀ z : ℂˣ, rt 7 (Sl2.dg z, 1) v = (z : ℂ) • v) (h : dq 7 1 v = 0) : v = 0 := by
  have L : LW 1 (inc 7 v) := lw_of gr co fun z => by rw [l, zpow_one]
  have R : RW 0 (inc 7 v) := rw_of gr co fun z => by rw [i, zpow_zero, Units.val_one, one_smul]
  have k : inc 7 v ∈ Submodule.span ℂ {tw 0 2 (mo 0 1 0 0) (mo 1 1 0 0), tw 0 3 (mo 0 1 0 0) (mo 0 0 1 1), tw 0 2 (mo 1 0 0 0) (mo 0 2 0 0)} := by
    refine table_lw so (by norm_num) (inc_low v) R L ?_ (by rw [an_h]; simp)
    rw [an_g]; simp only [List.forall_mem_cons, two_nu]
    exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp), by simp⟩
  obtain ⟨a, y, hy, e⟩ := Submodule.mem_span_insert.1 k
  obtain ⟨b, c, rfl⟩ := Submodule.mem_span_pair.1 hy
  have q := inc_dq gr co (N := 7) 1 v
  rw [h, map_zero, e] at q
  simp only [map_add, map_smul, Qb_two, Qb_three, smul_zero, zero_add] at q
  have a0 : a = 0 := by
    have := congrArg (T00 (Sum.elim ![0, 1] ![0, 0]) (Sum.elim ![1, 1] ![0, 1])) q
    simpa [T00_tw, μ, μb] using this
  have c0 : c = 0 := by
    have := congrArg (T00 (Sum.elim ![1, 0] ![0, 0]) (Sum.elim ![1, 1] ![0, 1])) q
    simpa [T00_tw, μ, μb] using this
  rw [a0, c0, zero_smul, zero_smul, add_zero, zero_add] at e
  have j := inc_rot gr co (N := 7) (1, Sl2.wl) v
  rw [i, e, map_smul, rotA_tw] at j
  have b0 : b = 0 := by
    have := congrArg (T03 (Sum.elim ![0, 1] ![0, 0]) (Sum.elim ![0, 0] ![1, 1])) j
    simp only [map_smul, T03_tw, map_mul, map_pow, rS_wr.1, rS_wr.2.1, rS_wr.2.2, map_neg, μ, μb, MvPolynomial.aeval_X] at this
    simp at this
    linear_combination (1 / 2 : ℂ) * this
  exact inc_inj (by rw [e, b0, zero_smul, map_zero])

include so ho gr co we in
/-- The closed left-highest fields of weights `(1/2, 1/2)` are the multiples of `e₀`. -/
theorem an_one (v : E 8) (l : ∀ z : ℂˣ, rt 8 (Sl2.dg z, 1) v = (z : ℂ) • v) (r : ∀ z : ℂˣ, rt 8 (1, Sl2.dg z) v = (z : ℂ) • v)
    (u : ∀ t, rt 8 (Sl2.up t, 1) v = v) (h : dq 8 0 v = 0) : ∃ b : ℂ, inc 8 v = b • e₀ := by
  have L : LW 1 (inc 8 v) := lw_of gr co fun z => by rw [l, zpow_one]
  have R : RW 1 (inc 8 v) := rw_of gr co fun z => by rw [r, zpow_one]
  obtain ⟨T, hT, hr, e⟩ := closed_weight ho gr co we (N := 7) (inc_low v) R (by rw [← inc_dq gr co, h, map_zero])
  have T0 : Qb 0 T = 0 := by
    refine LinearMap.mem_ker.1 (table_rw so (by norm_num) hT hr ?_ (by rw [show (1 + 1 : ℤ) = 2 from rfl, an_l]; simp))
    rw [show (1 + 1 : ℤ) = 2 from rfl, an_k]; simp only [List.forall_mem_cons, two_nu]
    exact ⟨Qb_tw (.inl rfl) (.inr rfl) _ _, Qb_tw (.inl rfl) (.inr rfl) _ _, by simp⟩
  rw [T0, add_zero] at e
  set X := tw 0 0 (μ 0 * μ 1 * μb 1) (μ 1) with hX
  set Y := tw 0 0 (μ 1 ^ 2 * μb 1) (μ 0) with hY
  have k : inc 8 v ∈ (Submodule.span ℂ {X, Y}).comap red.toLinearMap := by
    refine table_lw so (by norm_num) (inc_low v) R L ?_ (by rw [an_j]; simp)
    rw [an_i]
    simp only [List.forall_mem_cons, two_nu, Submodule.mem_comap, AlgHom.toLinearMap_apply, red_tw, rd0, rd0', rd1, rd2, rd3, rd3', tw_zero₁, tw_zero₂]
    refine ⟨?_, zero_mem _, ?_, zero_mem _, zero_mem _, by simp⟩
    · rw [tw_swap]
      refine Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ?_))
      rw [hX]; simp [mo]
    · refine Submodule.subset_span (Or.inr ?_)
      rw [Set.mem_singleton_iff, hY]; simp [mo]
  rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, ← e] at k
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 k
  have j := inc_rot gr co (N := 8) (Sl2.up 1, 1) v
  obtain ⟨u0, u1, u2⟩ := rS_up 1
  rw [u, ← hab, map_add, map_smul, map_smul, hX, hY, rotA_tw, rotA_tw] at j
  have ab : a + b = 0 := by
    have := congrArg (T00 (Sum.elim ![0, 1] ![0, 1]) (Sum.elim ![0, 1] ![0, 0])) j
    simp only [map_add, map_smul, T00_tw, map_mul, map_pow, map_sub, u0, u1, u2, μ, μb, MvPolynomial.aeval_X] at this
    simp at this
    linear_combination this
  refine ⟨b, ?_⟩
  rw [← hab, e₀, ← hX, ← hY, show a = -b by linear_combination ab]
  module

include so gr co in
theorem an_square (w : E 8) (h : freeM.LS 8 4 w) : ∃ c : ℂ, inc 8 w = c • v₀ := by
  have k : inc 8 w ∈ Submodule.span ℂ {v₀} := by
    refine table_rw so (by norm_num) (inc_low w) (inc_ls (gr := gr) (co := co) h).2 ?_ (by rw [show ((4 : ℕ) : ℤ) = 4 from rfl, an_n]; simp)
    rw [show ((4 : ℕ) : ℤ) = 4 from rfl, an_m]; simp only [List.forall_mem_cons, two_nu]
    refine ⟨Submodule.subset_span ?_, by simp⟩
    rw [Set.mem_singleton_iff, v₀, s2]; simp [mo]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 k
  exact ⟨c, hc.symm⟩

theorem inc_P : inc 7 (P 1) = tw 0 3 (μ 1) s2 := by
  refine inc_pr ?_
  rw [low_eq]
  refine ⟨?_, tw_inv _ _ _ _⟩
  exact Submodule.sum_mem _ fun c _ => mul_mem (S := {3}) (S' := {4}) (by rintro _ rfl _ rfl; norm_num)
    (lam_mem (a := 1) (b := 0) c (bi_μ 1) rfl rfl) (s2_mem c)
theorem P_ne : P 1 ≠ 0 := fun h => by
  have := congrArg (T03 (Sum.elim ![0, 1] ![0, 0]) (Sum.elim ![0, 0] ![0, 1])) (inc_P.symm.trans (by rw [h, map_zero]))
  simp [T03_tw, s2, μ, μb] at this
include gr co in
theorem P_rw (z : ℂˣ) : rt 7 (1, Sl2.dg z) (P 1) = (z : ℂ) ^ 2 • P 1 := inc_inj <| by
  rw [inc_rot gr co, map_smul, inc_P, rotA_tw, rS_μ_right, s2, map_pow, rS_dr, smul_pow, tw_smul₂]

end Recon.Free.Tab

namespace Recon
open LatticeGap LatticeDag.Ring Free Free.Tab

theorem anomalyFacts : AnomalyFacts freeM where
  live := an_live sorted Free.grade colour'
  low v h := an_low sorted homotopy Free.grade colour' weight v h.1 h.2
  three := an_three sorted Free.grade colour'
  shell (v : E 8) v0 h u q (w : E 8) w0 hw := by
    obtain ⟨b, hb⟩ := an_one sorted homotopy Free.grade colour' weight v h.1 h.2 u q
    obtain ⟨c, hc⟩ := an_square sorted Free.grade colour' w hw
    have b0 : b ≠ 0 := fun h => v0 (inc_inj (by rw [hb, h, zero_smul, map_zero]))
    have c0 : c ≠ 0 := fun h => w0 (inc_inj (by rw [hc, h, zero_smul, map_zero]))
    obtain ⟨κ, κ0, s⟩ := sph_of (sphere cut')
    have e := bracket_e₀ (Free.integral shape cut') cut' propPlus s (b⁻¹ • v) (c⁻¹ • w) (by rw [map_smul, hb, smul_smul, inv_mul_cancel₀ b0, one_smul])
      (by rw [map_smul, hc, smul_smul, inv_mul_cancel₀ c0, one_smul])
    rw [map_smul, map_smul, LinearMap.smul_apply, inv_smul_eq_iff₀ c0, inv_smul_eq_iff₀ b0, smul_smul, smul_smul] at e
    refine ⟨.X 0 * .X 1, (MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X ℂ 1), ?_, fun z => ?_⟩
    · change bracket _ 8 8 7 v w ≠ 0
      rw [e]; exact smul_ne_zero (by simp [b0, c0, κ0]) P_ne
    · change rt 7 _ (bracket _ 8 8 7 v w) = _ • bracket _ 8 8 7 v w
      rw [e, map_smul, P_rw Free.grade colour', smul_comm]

/-- **The leaf `SquareNotClosed`** from the short-distance frame. No circle: a proof of `ShortDistanceFrame` must not use the curl identity. -/
theorem squareNotClosed {P : Programme} (core : ShortDistanceFrame freeM P) (hF : P.FieldOperators) (hL : P.LorentzRestored)
    (hQ : DimUp P) : SquareNotClosed P := squareNotClosed_of core anomalyFacts hF hL hQ

end Recon

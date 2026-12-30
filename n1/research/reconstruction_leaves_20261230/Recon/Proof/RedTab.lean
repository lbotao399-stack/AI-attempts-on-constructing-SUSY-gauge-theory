import Recon.Proof.TableSearch
import Recon.Proof.Special

/-!
# The node `RedTab`: the cohomology with at most three letters, in the weights that occur
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free
open Tab

/-! ## Weight five: one letter has no invariants -/

/-- The four diagonal rotations. -/
def redSgns : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]
theorem redSgns_mem (k : Fin 4) : Matrix.diagonal (redSgns k) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).2 ?_, ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => by fin_cases k <;> fin_cases i <;> simp [redSgns])
  · rw [Matrix.det_diagonal]; fin_cases k <;> simp [redSgns, Fin.prod_univ_three]
theorem low5 {x : Alg} (h : x ∈ Low 5) : x = 0 := by
  have a : x ∈ LinearMap.ker (∑ k, (colour (Matrix.diagonal (redSgns k))).toLinearMap) := by
    refine (Submodule.span_le.2 ?_) h.1
    rintro _ ⟨L, ⟨h₀, hg, hw⟩, rfl⟩
    obtain ⟨l, L, rfl⟩ := List.exists_cons_of_ne_nil h₀
    have hl := good_wt (hg l (by simp))
    cases L with
    | cons m L =>
      have := good_wt (hg m (by simp))
      simp only [wt, List.map_cons, List.sum_cons] at hw; omega
    | nil =>
      obtain ⟨t, c, a⟩ := l
      have e (k) : colour (Matrix.diagonal (redSgns k)) (lt t c (pol a)) = (redSgns k c : ℂ) • lt t c (pol a) := by
        rw [colour_lt, Finset.sum_eq_single c (fun b _ hb => by rw [Matrix.diagonal_apply_ne _ hb]; simp)
            (fun h => absurd (Finset.mem_univ c) h)]; simp
      have z : ∑ k, (redSgns k c : ℂ) = 0 := by fin_cases c <;> simp [redSgns, Fin.sum_univ_four]
      rw [show word [(t, c, a)] = lt t c (pol a) by rw [← letter_eq (t, a) c]; simp [word, Ty.nm]]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sum_apply, AlgHom.toLinearMap_apply, e, ← Finset.sum_smul, z, zero_smul]
  simp only [LinearMap.mem_ker, LinearMap.sum_apply, AlgHom.toLinearMap_apply, of_inv (show x ∈ Inv from h.2) (redSgns_mem _)] at a
  simpa [← Nat.cast_smul_eq_nsmul ℂ] using a

/-! ## The lists -/

theorem red_a : L2 6 0 (· == 0) = [((0, 0, 1, 0, 0), 0, 1, 0, 0, 0), ((1, 0, 0, 0, 1), 1, 0, 0, 1, 0)] := by decide +kernel
theorem red_b : L3 6 0 (· == 0) = [] := by decide +kernel
theorem red_c : L2 8 0 (· == 3) = [((0, 0, 1, 0, 0), 2, 0, 2, 0, 0)] := by decide +kernel
theorem red_d : L3 8 0 (· == 3) = [] := by decide +kernel
theorem red_e : L2 9 0 (· == 3) = [((0, 0, 1, 0, 0), 2, 0, 2, 0, 0), ((1, 0, 0, 0, 1), 2, 0, 3, 1, 0), ((1, 0, 0, 1, 0), 2, 0, 3, 0, 1),
    ((1, 0, 1, 1, 1), 2, 0, 2, 0, 0)] := by decide +kernel
theorem red_f : L3 9 0 (· == 3) = [((0, 0, 1, 0, 0), (0, 0, 1, 0, 0), 0, 0, 1, 0, 0)] := by decide +kernel
theorem red_g : L2 10 2 (· == -2) = [((0, 0, 1, 0, 0), 0, 3, 0, 0, 2), ((0, 1, 0, 0, 0), 0, 2, 1, 0, 2), ((0, 1, 0, 0, 0), 1, 1, 0, 0, 2),
    ((0, 1, 1, 0, 1), 0, 2, 0, 0, 1), ((0, 2, 0, 0, 1), 1, 0, 0, 0, 1), ((1, 0, 0, 0, 1), 1, 2, 0, 1, 2), ((1, 0, 0, 1, 0), 1, 2, 0, 0, 3),
    ((1, 1, 0, 0, 2), 1, 1, 0, 1, 1), ((2, 2, 0, 0, 0), 3, 0, 0, 0, 2)] := by decide +kernel
theorem red_h : L3 10 2 (· == -2) = [((0, 1, 0, 0, 0), (0, 1, 0, 0, 0), 3, 0, 0, 0, 2), ((1, 0, 0, 0, 1), (1, 0, 0, 0, 1), 2, 2, 0, 0, 0)] := by
  decide +kernel

/-- Fields in the cohomology: it is enough to look at the images of the lists under `red`. -/
theorem table_red (so : Sorted) {N : ℕ} (hN : N ≤ 10) {r l : ℤ} {x : Alg} {M : Submodule ℂ Alg} (h : x ∈ Low N) (hr : RW r x) (hl : LW l x)
    (hx : red x = x) (h₂ : ∀ p ∈ L2 N r (· == l), red (two p.1.ty p.2.ty) ∈ M)
        (h₃ : ∀ p ∈ L3 N r (· == l), red (three p.1.ty p.2.1.ty p.2.2.ty) ∈ M) :
    x ∈ M := by
  have := table_lw so hN (M := M.comap red.toLinearMap) h hr hl h₂ h₃
  rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply, hx] at this

theorem ten (so : Sorted) (x) (h : x ∈ Low 10) (hl : LW (-2) x) (hr : RW 2 x) (hx : red x = x) (hs : ∀ s, rotA (Sl2.lo s, 1) x = x) :
    ∃ a b c : ℂ, x = a • sU + b • sG + c • sP := by
  set y : Alg := tw 0 0 (mo 0 1 0 0) (mo 3 0 0 2) with hy
  set y' : Alg := tw 0 0 (mo 1 0 0 0) (mo 2 1 0 2) with hy'
  have eP : sP = tw 0 0 (mo 2 0 0 1) (mo 1 1 0 1) := by simp only [sP, tw, lt0, mo, pow_zero, pow_one, one_mul, mul_one]
  have eG : sG = y' - y := by
    simp only [sG, hy, hy', tw, lt0, ← Finset.sum_sub_distrib, mo, pow_zero, pow_one, one_mul, mul_one, mul_assoc]
  have eU : sU = th 0 0 3 (mo 1 0 0 0) (mo 1 0 0 0) (mo 0 0 0 2) := by simp only [sU, th, lt0, lt3, mo, pow_zero, pow_one, one_mul, mul_one]
  have key : x ∈ Submodule.span ℂ {y, y', sP, sU} := by
    refine table_red so (by norm_num) h hr hl hx ?_ ?_
    · rw [red_g]
      simp only [List.forall_mem_cons, two_nu, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']
      simp only [tw_zero₁, tw_zero₂, zero_mem, true_and, and_true]
      refine ⟨Submodule.subset_span (by simp [hy]), Submodule.subset_span (by simp [hy']), ?_, by simp⟩
      rw [tw_swap, ← eP]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [red_h]
      simp only [List.forall_mem_cons, three_nu, red_th, rd0, rd0', rd1, rd2, rd3, rd3']
      rw [← eU]; exact ⟨Submodule.subset_span (by simp), by simp [th_zero₁]⟩
  simp only [Submodule.mem_span_insert, Submodule.mem_span_singleton] at key
  obtain ⟨a, _, ⟨b, _, ⟨c, _, ⟨d, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := key
  set v : Alg := tw 0 0 (mo 1 0 0 0) (mo 3 0 0 2) with hv
  have ry : rotA (Sl2.lo 1, 1) y = y - v := by
    rw [hy, hv, rotA_tw, ← tw_sub₁, rS_lo_mo, rS_lo_mo]; congr 1; simp only [mo, pow_zero, one_smul]; ring
  have ry' : rotA (Sl2.lo 1, 1) y' = y' - v := by
    rw [hy', hv, rotA_tw, ← tw_sub₂, rS_lo_mo, rS_lo_mo]; congr 1; simp only [mo, pow_zero, one_smul]; ring
  have rP : rotA (Sl2.lo 1, 1) sP = sP := by
    rw [eP, rotA_tw, rS_lo_mo, rS_lo_mo, show μ 0 ^ 2 * (μ 1 - (1 : ℂ) • μ 0) ^ 0 * (μb 0 ^ 0 * μb 1 ^ 1) = mo 2 0 0 1 by simp only [mo, pow_zero],
      show μ 0 ^ 1 * (μ 1 - (1 : ℂ) • μ 0) ^ 1 * (μb 0 ^ 0 * μb 1 ^ 1) = mo 1 1 0 1 - mo 2 0 0 1 by simp only [mo, one_smul]; ring,
      tw_sub₂, tw_same _ _ (by decide), sub_zero]
  have rU : rotA (Sl2.lo 1, 1) sU = sU := by rw [eU, rotA_th]; simp only [rS_lo_mo]; simp only [mo, pow_zero]
  have v0 : v ≠ 0 := fun e => by
    have b := (congrArg (T00 1 2) e).trans (map_zero _)
    rw [hv, T00_tw] at b
    simp [mo] at b
    norm_num at b
  have e := hs 1
  simp only [map_add, map_smul, ry, ry', rP, rU] at e
  have e' : (a + b) • v = 0 := by rw [← sub_eq_zero] at e; rw [← neg_eq_zero, ← e]; module
  have f : a = -b := eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 e').resolve_right v0)
  exact ⟨d, b, c, by rw [eG, f]; module⟩

/-- **The table of the cohomology.** -/
theorem redTab (so : Sorted) : RedTab where
  five _ h := low5 h
  six x h hl hr hx := by
    have : x ∈ Submodule.span ℂ {sS} := by
      refine table_red so (by norm_num) h hr hl.lw hx ?_ ?_
      · rw [red_a]
        simp only [List.forall_mem_cons, two_nu, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']
        simp only [tw_zero₁]
        refine ⟨?_, by simp⟩
        rw [tw_swap, show tw 0 0 (mo 1 0 0 0) (mo 0 1 0 0) = sS by simp only [sS, tw, lt0, mo, pow_zero, pow_one, one_mul, mul_one]]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · rw [red_b]; simp
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  eight x h hl hr hx := by
    refine (Submodule.mem_bot ℂ).1 (table_red so (by norm_num) h hr hl hx ?_ ?_)
    · rw [red_c]; simp only [List.forall_mem_cons, two_nu, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']; simp [tw_zero₁, tw_zero₂]
    · rw [red_d]; simp
  nine x h hl hr hx := by
    have : x ∈ Submodule.span ℂ {sK} := by
      refine table_red so (by norm_num) h hr hl hx ?_ ?_
      · rw [red_e]; simp only [List.forall_mem_cons, two_nu, red_tw, rd0, rd0', rd1, rd2, rd3, rd3']; simp [tw_zero₁, tw_zero₂]
      · rw [red_f]
        simp only [List.forall_mem_cons, three_nu, red_th, rd0, rd0', rd1, rd2, rd3, rd3']
        refine ⟨?_, by simp⟩
        rw [show mo 0 1 0 0 = μ 1 by simp only [mo, pow_zero, pow_one, one_mul, mul_one], sK_eq]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, hc.symm⟩
  ten := ten so

example : Sorted → RedTab := redTab
end Recon.Free
#print axioms Recon.Free.redTab

import Recon.Stmt.Tube
import SchwartzKernel.Integral
import SchwartzKernel.Kernel

/-! # Tools for `Insertion`

Energy bounds and the kernel of a product of fields, for a theory with `FieldLaws` only, and the integrability of matrix elements of translated
products. The proof of `word_bound` is the one of `SchwartzKernel/Leaves.lean`, which asks for `Fields T`. -/

noncomputable section

open scoped ContDiff SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeDag.FieldNodes SchwartzKernel

-- This instance on `Pts E k` also applies to `E4`, beside the usual one.
attribute [-instance] SchwartzKernel.instMeasurableSpacePts

namespace Recon.Ins

variable {T : Theory}

/-- The product of `k` smeared fields on the vacuum as a multilinear map of the tests. -/
def word (T : Theory) {k : ℕ} (V : Fin k → T.L) : MultilinearMap ℂ (fun _ : Fin k => Test) T.H :=
  (T.U.smooth.subtype.comp (LinearMap.applyₗ (R := ℂ) (M := T.U.smooth) (M₂ := T.U.smooth) T.Ω)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ k (Module.End ℂ T.U.smooth)).compLinearMap fun j => T.field (V j))

theorem word_apply {k : ℕ} (V : Fin k → T.L) (f : Fin k → Test) :
    word T V f = ((List.ofFn fun j => T.field (V j) (f j)).prod T.Ω : T.H) := by
  simp [word]

/-- Energy bounds of a product of smeared fields on a vector. -/
theorem word_bound (h : FieldLaws T) : ∀ {k : ℕ} (V : Fin k → T.L) (v : T.U.smooth) (n : ℕ),
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ f : Fin k → Test,
      ‖(T.U.energy n ((List.ofFn fun j => T.field (V j) (f j)).prod v) : T.H)‖ ≤ C * ∏ j, sn m (f j)
  | 0, V, v, n => ⟨‖(T.U.energy n v : T.H)‖, 0, norm_nonneg _, fun f => by simp⟩
  | k + 1, V, v, n => by
    obtain ⟨N, hN⟩ := h.field_bound (V 0)
    obtain ⟨C₁, s, h1⟩ := hN n
    obtain ⟨C₂, m, h2, hm⟩ := word_bound h (fun j => V j.succ) v (n + N)
    obtain ⟨m', hm'⟩ := sup_le_sn (V := E4) s
    refine ⟨|C₁| * C₂, max m m', by positivity, fun f => ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Fin.prod_univ_succ]
    have a1 : s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f 0) ≤ sn (max m m') (f 0) := (hm' _).trans (sn_mono (le_max_right _ _) _)
    have a2 : ∏ j : Fin k, sn m (f j.succ) ≤ ∏ j : Fin k, sn (max m m') (f j.succ) :=
      Finset.prod_le_prod (fun _ _ => sn_nonneg _ _) fun _ _ => sn_mono (le_max_left _ _) _
    calc _ ≤ C₁ * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f 0) *
          ‖(T.U.energy (n + N) ((List.ofFn fun j : Fin k => T.field (V j.succ) (f j.succ)).prod v) : T.H)‖ := h1 _ _
      _ ≤ |C₁| * sn (max m m') (f 0) * (C₂ * ∏ j : Fin k, sn (max m m') (f j.succ)) :=
          mul_le_mul (mul_le_mul (le_abs_self _) a1 (apply_nonneg _ _) (abs_nonneg _))
            ((hm _).trans (mul_le_mul_of_nonneg_left a2 h2)) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (sn_nonneg _ _))
      _ = _ := by ring

/-- The product of the fields on the vacuum is one continuous map of a test function of all points. -/
theorem exists_smearing (h : FieldLaws T) {k : ℕ} (V : Fin k → T.L) : ∃ Φ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H,
    ∀ (f : Fin k → Test) (P : 𝓢(Fin k → E4, ℂ)), (∀ x, P x = ∏ j, f j (x j)) →
      Φ P = ((List.ofFn fun j => T.field (V j) (f j)).prod T.Ω : T.H) := by
  obtain ⟨C, m, hC, hm⟩ := word_bound h V T.Ω 0
  obtain ⟨Φ, hΦ⟩ := exists_kernel (word T V) C hC m fun f => by
    have := hm f
    rwa [show ∀ v : T.U.smooth, T.U.energy 0 v = v from fun v => by simp [PoincareRep.energy], ← word_apply] at this
  exact ⟨Φ, fun f P hP => (hΦ f P hP).trans (word_apply V f)⟩

/-- A Schwartz function of the translations times a continuous functional of the translated function is integrable. -/
theorem shift_integrable (hS : ShiftFamily) {m : ℕ} (D P : 𝓢(Fin m → E4, ℂ)) (L : 𝓢(Fin m → E4, ℂ) →L[ℂ] ℂ) :
    Integrable fun a => D a * L (tr a P) := by
  obtain ⟨c, hi⟩ := hS m D P
  have hG : Continuous fun a => D a • tr a P := D.continuous.smul c
  refine (integrable_clm (fun a => D a • tr a P) hG (fun n => ?_) L).congr (Eventually.of_forall fun a => ?_)
  · refine Integrable.mono' (integrable_finset_sum (Finset.Iic (n, n)) fun i _ => hi i.1 i.2)
      ((continuous_sn n).comp hG).aestronglyMeasurable (Eventually.of_forall fun a => ?_)
    rw [Real.norm_of_nonneg (sn_nonneg _ _)]
    exact Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun i _ => apply_nonneg _ _) fun i hi' =>
      Finset.single_le_sum (f := fun i : ℕ × ℕ => SchwartzMap.seminorm ℂ i.1 i.2 (D a • tr a P)) (fun i _ => apply_nonneg _ _) hi'
  · show L (D a • tr a P) = _
    rw [map_smul, smul_eq_mul]

/-- The integrand of `Insertion` is integrable, for every smooth vector on the left. -/
theorem integrand_integrable (hP : ProductFunction) (hA : Attach) (hS : ShiftFamily) (h : FieldLaws T) {n : ℕ} (V : Fin (n + 1) → T.L)
    (f : Fin (n + 1) → Test) (s : Fin n → Test) (ρ : Test) (w : T.H) :
    Integrable fun a : Fin (n + 1) → E4 => (ρ (a 0) * ∏ j : Fin n, s j (a j.succ - a j.castSucc)) *
      ⟪w, ((List.ofFn fun j => T.field (V j) (SchwartzMap.compSubConstCLM ℂ (a j) (f j))).prod T.Ω : T.H)⟫_ℂ := by
  obtain ⟨Φ, hΦ⟩ := exists_smearing h V
  obtain ⟨P, hP1⟩ := hP (n + 1) f
  obtain ⟨S, hS1⟩ := hP n s
  obtain ⟨A, hA1⟩ := hA n ρ
  refine (shift_integrable hS (A S) P ((innerSL ℂ w).comp Φ)).congr (Eventually.of_forall fun a => ?_)
  show A S a * ⟪w, Φ (tr a P)⟫_ℂ = _
  rw [hA1, hS1, hΦ (fun j => SchwartzMap.compSubConstCLM ℂ (a j) (f j)) (tr a P) fun x => by simp [hP1]]

end Recon.Ins

import SchwartzKernel.Kernel
import LatticeDag.SectorNodes

/-! # The leaves `ProductsDense` and `JointSmearing`

Both are proved for the definitions of `LatticeDag/SectorNodes.lean`. `JointSmearing` uses the clause `field_bound` of `Fields` only. -/

noncomputable section

open scoped SchwartzMap InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag.Sectors

namespace SchwartzKernel

/-- **The leaf `ProductsDense`.** -/
theorem productsDense : ProductsDense := fun k => products_dense E4 k

/-- The product of `k` smeared fields on the vacuum as a multilinear map of the tests. -/
def word (T : Theory) {k : ℕ} (V : Fin k → T.L) : MultilinearMap ℂ (fun _ : Fin k => Test) T.H :=
  (T.U.smooth.subtype.comp (LinearMap.applyₗ (R := ℂ) (M := T.U.smooth) (M₂ := T.U.smooth) T.Ω)).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin ℂ k (Module.End ℂ T.U.smooth)).compLinearMap fun j => T.field (V j))

theorem word_apply (T : Theory) {k : ℕ} (V : Fin k → T.L) (f : Fin k → Test) :
    word T V f = ((List.ofFn fun j => T.field (V j) (f j)).prod T.Ω : T.H) := by
  simp [word]

/-- Energy bounds of a product of smeared fields on a vector. -/
theorem word_bound {T : Theory} (h : Fields T) : ∀ {k : ℕ} (V : Fin k → T.L) (v : T.U.smooth) (n : ℕ),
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
    have p0 : 0 ≤ ∏ j : Fin k, sn m (f j.succ) := Finset.prod_nonneg fun _ _ => sn_nonneg _ _
    calc _ ≤ C₁ * s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f 0) *
          ‖(T.U.energy (n + N) ((List.ofFn fun j : Fin k => T.field (V j.succ) (f j.succ)).prod v) : T.H)‖ := h1 _ _
      _ ≤ |C₁| * sn (max m m') (f 0) * (C₂ * ∏ j : Fin k, sn (max m m') (f j.succ)) :=
          mul_le_mul (mul_le_mul (le_abs_self _) a1 (apply_nonneg _ _) (abs_nonneg _))
            ((hm _).trans (mul_le_mul_of_nonneg_left a2 h2)) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (sn_nonneg _ _))
      _ = _ := by ring

/-- **The leaf `JointSmearing`.** -/
theorem jointSmearing : JointSmearing := fun T h k V => by
  obtain ⟨C, m, hC, hm⟩ := word_bound h V T.Ω 0
  have e : ∀ v : T.U.smooth, T.U.energy 0 v = v := fun v => by simp [PoincareRep.energy]
  obtain ⟨Φ, hΦ⟩ := exists_kernel (word T V) C hC m fun f => by
    have := hm f
    rwa [e, ← word_apply] at this
  exact ⟨Φ, fun f P hP => (hΦ f P hP).trans (word_apply T V f)⟩

end SchwartzKernel

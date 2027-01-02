import FieldOrdered
import FieldShift

/-! # Uniform control of moving tests from convergence on fixed ordered tests

The lattice functional is a finite sample sum, so it acts continuously
on the Banach family of smooth superpositions. Convergence on all fixed
ordered tests is therefore enough to control all the normalized differences
at once. The constant in the resulting estimate is independent of both
the lattice index and the translation index.
-/
namespace Paper.Reflection
open Filter ConnectedCutoff
open scoped SchwartzMap ContDiff Topology lp
noncomputable section
variable {k : ℕ} (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (l : Fin k → Field)
    (F : 𝓢(Fin k → Space,ℂ)) (v : Fin k → Space)

def latticeShiftFunctional (n : ℕ) : ℓ¹(ℕ,ℂ) →L[ℂ] ℂ :=
  ∑ x : Fin k → Lattice (N n),
    ((a n:ℂ)^(4*k) * expectation (β n) w (column x l (Z n))) •
      shiftEvaluation F v a (fun j => position (a n) (x j))

theorem latticeShiftFunctional_apply (n : ℕ) (z : ℓ¹(ℕ,ℂ)) :
    latticeShiftFunctional N a β w Z l F v n z =
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => shiftEvaluation F v a y z) := by
  simp only [latticeShiftFunctional,sum_apply,smul_apply,
    smul_eq_mul,latticeCorrelation]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold column
  exact mul_right_comm _ _ _

theorem latticeShiftFunctional_single (n i : ℕ) :
    latticeShiftFunctional N a β w Z l F v n (lp.single 1 i 1) =
      (a i : ℂ)⁻¹ *
        (latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + a i • v)) -
         latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) := by
  rw [latticeShiftFunctional_apply]
  simp only [shiftEvaluation_single,shiftDifference,latticeCorrelation,smul_eq_mul,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

variable {K : Set (Fin k → Space)} (hc : IsCompact K)
  (ho : K ⊆ {y | ∀ i j, i < j → y j 3 < y i 3})
  (h0 : Function.support F ⊆ K)
  (hs : ∀ i, Function.support (fun y => F (y + a i • v)) ⊆ K)

include hc ho h0 hs in
theorem shiftEvaluation_timeOrdered (z : ℓ¹(ℕ,ℂ)) :
    ∃ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ ∧
      (⇑φ = fun y => shiftEvaluation F v a y z) := by
  have ht := shiftEvaluation_tsupport F v a hc h0 hs z
  have hk : HasCompactSupport (fun y => shiftEvaluation F v a y z) :=
    hc.of_isClosed_subset (isClosed_tsupport _) ht
  exact ⟨hk.toSchwartzMap (shiftEvaluation_smooth F v a z),⟨hk,ht.trans ho⟩,rfl⟩

variable (h : ∀ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ →
    ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C)

include hc ho h0 hs h in
theorem latticeShift_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n i,
      ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + a i • v)) -
        latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F‖ ≤ |a i| * C := by
  let T := latticeShiftFunctional N a β w Z l F v
  have hb (z : ℓ¹(ℕ,ℂ)) : ∃ C : ℝ, ∀ n, ‖T n z‖ ≤ C := by
    obtain ⟨φ,hφ,he⟩ := shiftEvaluation_timeOrdered a F v hc ho h0 hs z
    obtain ⟨C,hC⟩ := h φ hφ
    refine ⟨C,fun n => ?_⟩
    unfold T
    rw [latticeShiftFunctional_apply,← he]
    exact hC n
  obtain ⟨C,hC⟩ := banach_steinhaus (g:=T) hb
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun n i => ?_⟩
  by_cases hz : a i = 0
  · simp only [hz,zero_smul,add_zero,sub_self,norm_zero,abs_zero,zero_mul,le_refl]
  have hn := (T n).le_opNorm (lp.single 1 i 1)
  unfold T at hn
  rw [latticeShiftFunctional_single,lp.norm_single zero_lt_one,norm_one,mul_one,
    norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs] at hn
  exact (inv_mul_le_iff₀ (abs_pos.mpr hz)).mp (hn.trans (hC n))

include hc ho h0 hs h in
theorem latticeShift_difference_tendsto (hz : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + a n • v)) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := latticeShift_uniform N a β w Z l F v hc ho h0 hs h
  exact squeeze_zero_norm (fun n => hC n n)
    (by simpa only [abs_zero,zero_mul] using hz.abs.mul_const C)

end
end Paper.Reflection

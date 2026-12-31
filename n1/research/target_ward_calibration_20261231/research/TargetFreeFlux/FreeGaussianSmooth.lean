import TargetFreeFlux.FreeGaussianData

/-! Smoothness of the actual concrete free-Gaussian point producer.
All derivative kernels are rational smooth away from their diagonal;
normal Wick recursion is finite at each fixed tuple of raw words. -/
noncomputable section
open scoped BigOperators ContDiff
open LatticeGap GoT
namespace LinearJets.RadialGaussian

def nz : Set R4 := {x | x ≠ 0}

theorem nz_open : IsOpen nz := isOpen_ne_fun continuous_id continuous_const

theorem normSq_pos (x : R4) (h : x ≠ 0) : 0 < normSq x := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! q; exact h (funext q)
  have a : 0 < x i*x i := mul_self_pos.mpr hi
  have b := Finset.single_le_sum (s:=Finset.univ) (f:=fun μ : Fin 4 => x μ*x μ)
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact a.trans_le b

theorem normSq_smooth : ContDiff ℝ ∞ normSq := by
  unfold normSq
  fun_prop

theorem scalar_smooth : ContDiffOn ℝ ∞ scalar nz := by
  have hden : ContDiffOn ℝ ∞ (fun x : R4 => (normSq x : ℂ)) nz :=
    (Complex.ofRealCLM.contDiff.comp normSq_smooth).contDiffOn
  have h : scalar = fun x => κ * (normSq x : ℂ)⁻¹ := funext fun x => div_eq_mul_inv _ _
  rw [h]
  exact contDiffOn_const.mul (hden.inv fun x hx => by exact_mod_cast (normSq_pos x hx).ne')

theorem partial_smooth (μ : Fin 4) {f : R4 → ℂ} (h : ContDiffOn ℝ ∞ f nz) :
    ContDiffOn ℝ ∞ (partialDeriv μ f) nz := by
  exact (h.fderiv_of_isOpen nz_open (by simp)).clm_apply contDiffOn_const

theorem partials_smooth (ds : Directions) {f : R4 → ℂ} (h : ContDiffOn ℝ ∞ f nz) :
    ContDiffOn ℝ ∞ (partials ds f) nz := by
  induction ds with
  | nil => exact h
  | cons μ ds ih => exact partial_smooth μ ih

theorem curvature_smooth (ρ σ τ υ : Fin 4) : ContDiffOn ℝ ∞ (curvatureKernel ρ σ τ υ) nz := by
  have h (a b : Fin 4) : ContDiffOn ℝ ∞ (partialDeriv a (partialDeriv b scalar)) nz := partial_smooth a (partial_smooth b scalar_smooth)
  unfold curvatureKernel
  exact (((contDiffOn_const.mul (h ρ τ)).sub (contDiffOn_const.mul (h ρ υ))).sub
    (contDiffOn_const.mul (h σ τ))).add (contDiffOn_const.mul (h σ υ)) |>.neg

theorem spinor_smooth (α β : Fin 4) : ContDiffOn ℝ ∞ (spinorKernel α β) nz := by
  have hden : ContDiffOn ℝ ∞ (fun x : R4 => (normSq x : ℂ)) nz :=
    (Complex.ofRealCLM.contDiff.comp normSq_smooth).contDiffOn
  have hnum : ContDiffOn ℝ ∞
      (fun x : R4 => -κ * ∑ μ, ∑ γ, (x μ : ℂ) * XuGap.ActualFiniteSU2OverlapU01.gammaSpin μ α γ * oldCinv γ β) nz := by
    refine contDiffOn_const.mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun γ _ => ?_)
    exact (((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ μ)).contDiffOn).mul contDiffOn_const).mul contDiffOn_const
  have h : spinorKernel α β = fun x =>
      (-κ * ∑ μ, ∑ γ, (x μ : ℂ) * XuGap.ActualFiniteSU2OverlapU01.gammaSpin μ α γ * oldCinv γ β) *
      ((normSq x : ℂ) ^ 2)⁻¹ := funext fun x => div_eq_mul_inv _ _
  rw [h]
  exact hnum.mul ((hden.pow 2).inv fun x hx => pow_ne_zero _ (by exact_mod_cast (normSq_pos x hx).ne'))

theorem pair_smooth (p q : Factor) : ContDiffOn ℝ ∞ (pairKernel p q) nz := by
  rcases p with ⟨(⟨ds,ρ,σ⟩|⟨ds,α⟩),a⟩ <;>
    rcases q with ⟨(⟨es,τ,υ⟩|⟨es,β⟩),b⟩
  · unfold pairKernel
    dsimp only
    split_ifs
    · exact contDiffOn_const.mul (partials_smooth _ (curvature_smooth _ _ _ _))
    · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · unfold pairKernel
    dsimp only
    split_ifs
    · exact contDiffOn_const.mul (partials_smooth _ (spinor_smooth _ _))
    · exact contDiffOn_const

def distinctPoints (k : ℕ) : Set (Fin k → R4) := {x | Function.Injective x}

theorem pair_on_tuple {k : ℕ} {a b : Tagged k} (h : a.slot ≠ b.slot) :
    ContDiffOn ℝ ∞ (fun x : Fin k → R4 => pairKernel a.atom b.atom (x a.slot-x b.slot)) (distinctPoints k) := by
  apply (pair_smooth _ _).comp
  · exact ((contDiff_apply ℝ R4 a.slot).sub (contDiff_apply ℝ R4 b.slot)).contDiffOn
  · intro x hx
    exact fun e => h (hx (sub_eq_zero.mp e))

theorem wickRec_smooth {k : ℕ} (n : ℕ) (l : List (Tagged k)) :
    ContDiffOn ℝ ∞ (fun x : Fin k → R4 => wickRec x n l) (distinctPoints k) := by
  induction n generalizing l with
  | zero => cases l <;> exact contDiffOn_const
  | succ n ih =>
    cases l with
    | nil => exact contDiffOn_const
    | cons a l =>
      simp only [wickRec]
      apply ContDiffOn.sum
      intro i hi
      by_cases h : a.slot ≠ (l.get i).slot ∧ isOdd a.atom=isOdd (l.get i).atom
      · simp only [if_pos h]
        exact (contDiffOn_const.mul (pair_on_tuple h.1)).mul (ih _)
      · simp only [if_neg h]
        exact contDiffOn_const

theorem wickWord_smooth {k : ℕ} (w : Fin k → FreeMonoid Factor) :
    ContDiffOn ℝ ∞ (fun x : Fin k → R4 => wickWord x w) (distinctPoints k) := by
  unfold wickWord
  exact wickRec_smooth _ _

theorem oldCoords_injective : Function.Injective oldCoords := by
  intro x y h
  ext i
  have q := congrFun h (i-1)
  simpa [oldCoords] using q

theorem oldCoords_smooth : ContDiff ℝ ∞ oldCoords := by
  apply contDiff_pi.mpr
  intro μ
  exact (EuclideanSpace.proj (𝕜 := ℝ) (μ + 1)).contDiff

end LinearJets.RadialGaussian

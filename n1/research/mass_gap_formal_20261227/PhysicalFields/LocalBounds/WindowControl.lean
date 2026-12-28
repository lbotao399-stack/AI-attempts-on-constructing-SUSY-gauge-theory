import LocalBounds.InwardBlocks
/-!
# Bounds for restoring the constant part of a scalar field

A single-field term costs at most the norm of its original cutoff
block. This bound is uniform in the translating vector and in the
whole sequence of regularizations.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
local notation "OpH" => H →L[ℂ] H

def Compose.lowerControl (n : ℕ) (f : ℝ → ℕ → OpH) : Prop :=
  ∃ A : ℝ, ∀ r : ℝ, rayFloor n ≤ r → CauchySeq (f r) ∧ ∀ j, ‖f r (n+j)‖ ≤ A

theorem Compose.lower_add {n : ℕ} {f h k : ℝ → ℕ → OpH}
    (a : lowerControl n f) (b : lowerControl n h) (c : ℂ)
    (eq : ∀ r j, k r j = f r j + c • h r j) : lowerControl n k := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  refine ⟨A+‖c‖*B,?_⟩
  intro r hr
  have er : k r = fun j => f r j + c • h r j := funext (eq r)
  rw [er]
  constructor
  · exact ((cauchy_lim (ha r hr).1).add ((cauchy_lim (hb r hr).1).const_smul c)).cauchySeq
  · intro j
    refine (norm_add_le _ _).trans (add_le_add ((ha r hr).2 j) ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((hb r hr).2 j) (norm_nonneg _)

theorem Compose.site_single_bound (g : Generators m)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (A : Point s) (he : 0 < e) (x : Spacetime) (j : ℕ) :
    ‖cutAt s e (siteRead g pos A j x)‖ ≤ ‖A.block e‖ := by
  rw [cutAt,dif_pos he]
  change ‖s.compress he.le (lineOperator g pos A (siteTest j) x)‖ ≤ _
  rw [line_cut g pos A _ he x]
  have hi : Integrable (fun t => ‖siteTest j t‖ * ‖A.block e‖) volume :=
    (siteTest j).integrable.norm.mul_const _
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards with t
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left ((m.tr e).bound _ _) (norm_nonneg _)
  · rw [integral_mul_const,site_mass,one_mul]

theorem Compose.lower_single (g : Generators m)
    (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (A : Point s) (he : 0 < e) (n : ℕ) (x : ℝ → Spacetime)
    {f : ℝ → ℕ → OpH} (h : ∀ r j, f r j = cutAt s e (siteRead g pos A j (x r))) :
    lowerControl n f := by
  refine ⟨‖A.block e‖,?_⟩
  intro r _
  rw [show f r = fun j => cutAt s e (siteRead g pos A j (x r)) from funext (h r)]
  exact ⟨(site_cut_limit g pos A he (x r)).cauchySeq,
    fun _ => site_single_bound g pos A he (x r) _⟩

section
variable {A B : Type} [Ring A] [Algebra ℂ A] [AddCommGroup B] [Module ℂ B]
  {Q P T : A} (L : A →ₗ[ℂ] B) (Y : SeparatedSite Q P T) (c : ℂ) (X : A)

theorem Compose.restore_first :
    L ((Y.center 0).s * X) = L ((Y.center c).s * X) + c • L X := by
  simp only [SeparatedSite.center,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,
    sub_add_cancel,zero_smul,sub_zero]

theorem Compose.restore_second :
    L (X * (Y.center 0).s) = L (X * (Y.center c).s) + c • L X := by
  simp only [SeparatedSite.center,mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,
    sub_add_cancel,zero_smul,sub_zero]
end

#print axioms XuGap.Compose.lower_add
#print axioms XuGap.Compose.site_single_bound
#print axioms XuGap.Compose.lower_single
#print axioms XuGap.Compose.restore_first
#print axioms XuGap.Compose.restore_second
end XuGap

import LocalBounds.RigidCore

/-!
A unitary that expands each positive-energy band by at most a
fixed multiplicative constant preserves the smooth-energy domain.
The proof applies the growth bound to the original shell series.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose
open Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 4500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {S Λ : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : PointFamily m Λ} {w : Momentum} {r : ℝ}
    {n : ℕ} {M : ℝ} {W : ℕ → Ops D}
local notation "OpH" => H →L[ℂ] H

variable {U : H ≃ₗᵢ[ℂ] H} {C : ℝ}


def Compose.mapsBands (s : Sector D) (U : H ≃ₗᵢ[ℂ] H) (C : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ v : H, s.P d v = v → s.P (C*d) (U v) = U v

theorem Compose.band_term (h : mapsBands s U C) (hc : 0 ≤ C) (i j p : ℕ) (v : D) :
    (1+(j:ℝ))^p * ‖s.panel j (U (s.panel i v))‖ ≤
      (1+C)^p * s.weight v p i := by
  by_cases hji : (j:ℝ) ≤ C*((i:ℝ)+1)
  · have h₁ : (1+(j:ℝ))^p ≤ (1+C)^p * (1+(i:ℝ))^p := by
      rw [← mul_pow]
      gcongr
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    have h₂ := (s.panel j).le_of_opNorm_le (s.panel_contract j) (U (s.panel i v))
    rw [U.norm_map,one_mul] at h₂
    unfold Sector.weight
    rw [← mul_assoc]
    exact mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
  · have he := h ((i:ℝ)+1) (by positivity) (s.panel i v)
      (DFunLike.congr_fun (s.panel_high i le_rfl).1 (v:H))
    have hj := lt_of_not_ge hji
    have jpos : 0 < (j:ℝ) := (show 0 ≤ C*((i:ℝ)+1) by positivity).trans_lt hj
    have fix : s.P j (U (s.panel i v)) = U (s.panel i v) := by
      exact (congrArg (s.P j) he.symm).trans
        ((s.nest (by positivity) hj.le _).trans he)
    have nz : j ≠ 0 := by exact_mod_cast jpos.ne'
    have hz : s.panel j (U (s.panel i v)) = 0 := by
      exact (congrArg (s.panel j) fix.symm).trans
        (DFunLike.congr_fun (s.panel_low nz).2 _)
    rw [hz,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (s.weight_pos v p i)

theorem Compose.band_estimate (h : mapsBands s U C) (hc : 0 ≤ C) (j p : ℕ) (v : D) :
    (1+(j:ℝ))^p * ‖s.panel j (U v)‖ ≤ (1+C)^p * ∑' i, s.weight v p i := by
  have h₁ := (((s.panel j).continuous.tendsto _).comp
    ((U.continuous.tendsto _).comp (s.panels_limit v))).norm.const_mul ((1+(j:ℝ))^p)
  have h₂ := ((s.weight_sum v p).hasSum.tendsto_sum_nat).const_mul ((1+C)^p)
  apply le_of_tendsto_of_tendsto' h₁ h₂
  intro k
  simp only [Function.comp_apply,map_sum]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => band_term h hc i j p v

theorem Compose.band_domain (h : mapsBands s U C) (hc : 0 ≤ C) (v : D) : U v ∈ D := by
  let y : ℕ → D := fun j => ⟨s.panel j (U v),s.panel_core j _⟩
  have hy (j : ℕ) : y j ∈ s.shell j := by
    rw [s.in_shell]
    exact DFunLike.congr_fun (s.panel_idem j) (U v)
  have rapid : Sector.Rapid y := by
    intro p
    exact ⟨_,mul_nonneg (by positivity) (tsum_nonneg (s.weight_pos v p)),
      fun j => band_estimate h hc j p v⟩
  obtain ⟨x,hx⟩ := s.assemble y rapid hy
  have he : (x:H) = U v := by
    refine tendsto_nhds_unique ((s.panels_limit x).congr' (Eventually.of_forall fun n => ?_))
      (s.panels_limit (U v))
    exact Finset.sum_congr rfl fun j _ => hx j
  exact he ▸ x.property

#print axioms XuGap.Compose.band_term
#print axioms XuGap.Compose.band_estimate
#print axioms XuGap.Compose.band_domain
end XuGap

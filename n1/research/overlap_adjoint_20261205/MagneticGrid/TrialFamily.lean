import GramEstimate
import GroundGrade

/-!
# Uniform estimates on the span from the free transported kernel
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)
open XuGap.NativePTransitions947 (Vec)
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def sampleSpace (n : ℕ) (v : ι → Vec → Fiber) :=
  span ℂ (Set.range fun i => sample n (v i))

def testColumns (v : ι → Vec → Fiber) : Prop :=
  ∀ i, ContDiff ℝ 2 (v i) ∧ periodicColor (v i) ∧ harmonic 0 (v i)

def gramControl (v : ι → Vec → Fiber) : Prop :=
  ∀ i j, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n],
    ‖(if i=j then (1:ℂ) else 0) - ⟪sample n (v i),sample n (v j)⟫_ℂ‖ ≤ C/(n:ℝ)

variable {v : ι → Vec → Fiber}

omit [Nonempty ι] in
theorem common_gram (g : gramControl v) :
    ∃ N : ℕ, ∀ (n : ℕ) [NeZero n], N ≤ n →
      ∃ r : ℝ, r ≤ 1 ∧ (Fintype.card ι:ℝ)*r ≤ 1/2 ∧
        closeGram (fun i => sample n (v i)) r := by
  choose C _ h using g
  obtain ⟨D,b⟩ := (Set.finite_range (fun x : ι × ι => C x.1 x.2)).bddAbove
  obtain ⟨N,d⟩ := exists_nat_gt (max (2*Fintype.card ι*D) D)
  refine ⟨N,?_⟩
  intro n _ ge
  have p : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u : max (2*Fintype.card ι*D) D ≤ n :=
    d.le.trans (Nat.cast_le.mpr ge)
  refine ⟨D/n,(div_le_one p).mpr ((le_max_right _ _).trans u),?_,?_⟩
  · rw [←mul_div_assoc]
    exact (div_le_iff₀ p).mpr (by linarith only [(le_max_left _ _).trans u])
  · intro i j
    exact (h i j n).trans (div_le_div_of_nonneg_right (b ⟨(i,j),rfl⟩) p.le)

omit [DecidableEq ι] in
theorem common_word (q : testColumns v) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) [NeZero n], ∀ k i,
      ‖word k (seam (reference 0 n)) (asSite (sample n (v i)))‖ ≤ D*(n:ℝ)⁻¹^2 := by
  choose C c h using fun i => sampled_trial _ (q i).1 (q i).2.1 (q i).2.2
  obtain ⟨D,b⟩ := (Set.finite_range C).bddAbove
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine ⟨D,(c j).trans_le (b (mem_range_self j)),?_⟩
  intro n _ k i
  exact (h i n k).trans (mul_le_mul_of_nonneg_right (b (mem_range_self i)) (sq_nonneg _))

theorem trial_family (q : testColumns v) (g : gramControl v) (B : ℝ) (hb : 0 ≤ B) :
    ∃ (N : ℕ) (D : ℝ), 0 < D ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      finrank ℂ (sampleSpace n v) = Fintype.card ι ∧
      ∀ (k : ℕ) (T : Fields n →ₗ[ℂ] Fields n),
        (∀ u ∈ sampleSpace n v, ‖T u - word k (seam (reference 0 n)) (asSite u)‖ ≤
          B*(n:ℝ)⁻¹^2*‖u‖) →
        ∀ u ∈ sampleSpace n v, ‖T u‖ ≤ D*(n:ℝ)⁻¹^2*‖u‖ := by
  obtain ⟨N,hN⟩ := common_gram g
  obtain ⟨A,hA,hw⟩ := common_word q
  have : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N,4*Fintype.card ι*(2*B+A),by positivity,?_⟩
  intro n _ ge
  obtain ⟨r,hr,small,c⟩ := hN n ge
  refine ⟨trial_rank c hr small,?_⟩
  intro k T err u hu
  have t (i : ι) : ‖T (sample n (v i))‖ ≤ (2*B+A)*(n:ℝ)⁻¹^2 := by
    let y := sample n (v i)
    let w := word k (seam (reference 0 n)) (asSite y)
    have h : y ∈ sampleSpace n v := subset_span (mem_range_self i)
    have a := (err y h).trans (mul_le_mul_of_nonneg_left (one_column c hr i) (by positivity))
    have l : ‖T y‖ ≤ ‖T y-w‖ + ‖w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (T y-w) w
    exact l.trans ((add_le_add a (hw n k i)).trans_eq (by ring))
  exact (trial_operator c hr small T (by positivity : 0 ≤ (2*B+A)*(n:ℝ)⁻¹^2) t u hu).trans_eq (by ring)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.common_gram
#print axioms XuGap.MagneticGrid.common_word
#print axioms XuGap.MagneticGrid.trial_family

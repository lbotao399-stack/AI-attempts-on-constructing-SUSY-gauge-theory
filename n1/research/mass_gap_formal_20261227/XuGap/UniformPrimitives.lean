import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Uniform solutions in the finite charge complexes

After putting the three weight spaces into common coordinates, the
two consecutive charge maps can vary with the chosen theory. We need
exactness at the limiting pair and the chain identity in nearby pairs.
The two maps splitting the limiting identity need not be orthogonal.
-/

noncomputable section
open Filter Topology
namespace XuGap

variable {𝕜 A B C : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup A] [NormedSpace 𝕜 A]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B] [FiniteDimensional 𝕜 B]
  [NormedAddCommGroup C] [NormedSpace 𝕜 C]

/-- An algebraic section on the range can be extended to the target. -/
theorem chargeSection (f : A →L[𝕜] B) :
    ∃ r : B →L[𝕜] A, ∀ x, f (r (f x)) = f x := by
  let l := f.toLinearMap
  obtain ⟨s, hs⟩ := l.rangeRestrict.exists_rightInverse_of_surjective l.range_rangeRestrict
  obtain ⟨r, hr⟩ := s.exists_extend
  refine ⟨r.toContinuousLinearMap, ?_⟩
  intro x
  have h₁ : r (l x) = s (l.rangeRestrict x) :=
    LinearMap.congr_fun hr (l.rangeRestrict x)
  have h₂ := LinearMap.congr_fun hs (l.rangeRestrict x)
  change l (r (l x)) = l x
  rw [h₁]
  exact congrArg Subtype.val h₂

/-- At the limiting pair, split the identity across the two arrows. -/
theorem chargeSplitting [FiniteDimensional 𝕜 C] (d : A →L[𝕜] B) (e : B →L[𝕜] C)
    (exactAt : ∀ x, e x = 0 → ∃ y, d y = x) :
    ∃ (r : B →L[𝕜] A) (s : C →L[𝕜] B), ∀ x, d (r x) + s (e x) = x := by
  obtain ⟨r, hr⟩ := chargeSection d
  obtain ⟨s, hs⟩ := chargeSection e
  refine ⟨r, s - d.comp (r.comp s), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := exactAt (x - s (e x)) (by rw [map_sub, hs, sub_self])
  have hp : d (r (x - s (e x))) = x - s (e x) := by
    rw [← hy, hr]
  rw [map_sub, map_sub] at hp
  change d (r x) + (s (e x) - d (r (s (e x)))) = x
  rw [add_sub_left_comm, hp, add_sub_cancel]

/-- A quantitative inverse on the moving closed subspace. The norm is
bounded by twice the cost of the first half of the old splitting. -/
theorem chargePerturbation (d d' : A →L[𝕜] B) (e e' : B →L[𝕜] C)
    (r : B →L[𝕜] A) (s : C →L[𝕜] B)
    (split : ∀ x, d (r x) + s (e x) = x)
    (complex : ∀ y, e' (d' y) = 0)
    (small : ‖d - d'‖ * ‖r‖ + ‖s‖ * ‖e - e'‖ ≤ 1/2) :
    ∃ R : (LinearMap.ker e') →L[𝕜] A,
      ‖R‖ ≤ 2 * ‖r‖ ∧ ∀ x, d' (R x) = x := by
  let Z := LinearMap.ker e'
  let T : Z →ₗ[𝕜] Z := ((d'.toLinearMap.comp r.toLinearMap).comp Z.subtype).codRestrict
    Z (fun x => complex (r x))
  have bound (z : Z) : ‖z‖ ≤ 2 * ‖T z‖ := by
    have hz : e' z = 0 := z.property
    have h : (z : B) - d' (r z) = (d - d') (r z) + s ((e - e') z) := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply, hz,
        sub_zero, sub_add_eq_add_sub, split]
    have est : ‖(z : B) - d' (r z)‖ ≤ 1/2 * ‖(z : B)‖ := by
      rw [h]
      calc
        _ ≤ ‖(d - d') (r z)‖ + ‖s ((e - e') z)‖ := norm_add_le _ _
        _ ≤ ‖d - d'‖ * (‖r‖ * ‖(z : B)‖) + ‖s‖ * (‖e - e'‖ * ‖(z : B)‖) :=
          add_le_add (((d - d').le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (r.le_opNorm _) (norm_nonneg _)))
            ((s.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((e - e').le_opNorm _) (norm_nonneg _)))
        _ = (‖d - d'‖ * ‖r‖ + ‖s‖ * ‖e - e'‖) * ‖(z : B)‖ := by
          rw [add_mul, mul_assoc, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right small (norm_nonneg _)
    change ‖(z : B)‖ ≤ 2 * ‖d' (r z)‖
    linarith [norm_sub_norm_le (z : B) (d' (r z))]
  have inj : Function.Injective T := by
    intro z w h
    have he : T (z - w) = 0 := by rw [map_sub, h, sub_self]
    have hn := bound (z - w)
    rw [he, norm_zero, mul_zero] at hn
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hn)
  let U := LinearEquiv.ofInjectiveEndo T inj
  let V : Z →L[𝕜] B := (Z.subtype.comp U.symm.toLinearMap).toContinuousLinearMap
  refine ⟨r.comp V, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (by exact mul_nonneg (by norm_num) (norm_nonneg _))
    intro z
    have hz : ‖V z‖ ≤ 2 * ‖z‖ := by
      have h := bound (U.symm z)
      change ‖U.symm z‖ ≤ 2 * ‖U (U.symm z)‖ at h
      rw [U.apply_symm_apply] at h
      exact h
    calc
      _ ≤ ‖r‖ * ‖V z‖ := r.le_opNorm _
      _ ≤ ‖r‖ * (2 * ‖z‖) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ = 2 * ‖r‖ * ‖z‖ := by rw [← mul_assoc, mul_comm ‖r‖]
  · intro z
    exact congrArg Subtype.val (U.apply_symm_apply z)

/-- Only the limiting complex needs an exactness input. This yields
one bound and a linear choice of primitive for every nearby complex
in the family. The kernel dimensions need no separate hypothesis. -/
theorem uniformChargePrimitives [FiniteDimensional 𝕜 C] {ι : Type*} {l : Filter ι}
    (d : A →L[𝕜] B) (e : B →L[𝕜] C)
    (D : ι → A →L[𝕜] B) (E : ι → B →L[𝕜] C)
    (hd : Tendsto D l (𝓝 d)) (he : Tendsto E l (𝓝 e))
    (complex : ∀ᶠ i in l, ∀ y, E i (D i y) = 0)
    (exactAt : ∀ x, e x = 0 → ∃ y, d y = x) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in l, ∃ R : (LinearMap.ker (E i)) →L[𝕜] A,
      ‖R‖ ≤ K ∧ ∀ x, D i (R x) = x := by
  obtain ⟨r, s, h⟩ := chargeSplitting d e exactAt
  have lim : Tendsto (fun i => ‖d - D i‖ * ‖r‖ + ‖s‖ * ‖e - E i‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
      (((tendsto_const_nhds (x := d)).sub hd).norm.mul_const ‖r‖).add
        (((tendsto_const_nhds (x := e)).sub he).norm.const_mul ‖s‖)
  refine ⟨2 * ‖r‖ + 1, by linarith [norm_nonneg r], ?_⟩
  filter_upwards [complex, lim.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)] with i hi hsmall
  obtain ⟨R, hR, hR'⟩ := chargePerturbation d (D i) e (E i) r s h hi hsmall.le
  exact ⟨R, hR.trans (le_add_of_nonneg_right zero_le_one), hR'⟩

#print axioms XuGap.chargeSection
#print axioms XuGap.chargeSplitting
#print axioms XuGap.chargePerturbation
#print axioms XuGap.uniformChargePrimitives

end XuGap

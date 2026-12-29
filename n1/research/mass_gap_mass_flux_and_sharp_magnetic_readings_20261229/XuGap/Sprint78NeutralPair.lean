import BandCount
import XuGap.Sprint26Source

/-!
# The actual neutral pair after regular occupied columns are removed

The minus sign in gridJ_apply matters. The second neutral column is
sent to the first in the physical slots. We need no choice of a basis
for the moving six-dimensional receiver.
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

theorem initial_in (n : ℕ) (i : Fin 2) : initial n i ∈ trialMinus n :=
  subset_span (Set.mem_range_self i)

theorem initial_pair (n : ℕ) :
    gridJ physicalJ (initial n 1) = initial n 0 := by
  apply PiLp.ext
  intro x
  rw [gridJ_apply]
  change -physicalJ ((n:ℝ)⁻¹^2 • oppositeColumn 1 (vertex x)) =
    (n:ℝ)⁻¹^2 • oppositeColumn 0 (vertex x)
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [physicalJ_apply, oppositeColumn, neutralColumn, colored, physical_color,
      toPhysical, otherAxis, MagneticGrid.unitSpin, neutral, Pi.single_apply, Complex.real_smul]
  all_goals split <;> simp

theorem neutral_complement (v : Fields n) (hv : v ∈ (trialMinus n)ᗮ) :
    gridJ physicalJ v ∈ (trialMinus n)ᗮ := by
  have h := (trialMinus n).mem_orthogonal v |>.mp hv
  have a := field_anti (initial n 1) v
  have b := field_anti (initial n 0) v
  rw [initial_pair, h _ (initial_in n 1), map_zero] at a
  have j : gridJ physicalJ (initial n 0) = -initial n 1 := by
    rw [← initial_pair, field_square]
  rw [j, inner_neg_left, h _ (initial_in n 0), map_zero, neg_eq_zero] at b
  apply ((trialMinus n).mem_orthogonal _).mpr
  intro w hw
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hw
  change (∑ i, c i • initial n i) = w at hc
  rw [← hc, Fin.sum_univ_two, inner_add_left, inner_smul_left, inner_smul_left, a, b]
  ring

theorem pair_energy (x : Fields n) (a b : ℂ) :
    ‖a • gridJ physicalJ x + b • x‖^2 = (‖a‖^2 + ‖b‖^2) * ‖x‖^2 := by
  have h := field_anti x (gridJ physicalJ x)
  rw [field_square, inner_neg_right, inner_conj_symm] at h
  have z : ⟪gridJ physicalJ x,x⟫_ℂ = 0 := by
    have e : (2 : ℂ) * ⟪gridJ physicalJ x,x⟫_ℂ = 0 := by
      rw [two_mul]
      exact (congrArg (fun y => y + ⟪gridJ physicalJ x,x⟫_ℂ) h).symm.trans (neg_add_cancel _)
    exact (mul_eq_zero.mp e).resolve_left (by norm_num)
  have l := congrArg norm (field_anti x x)
  rw [Complex.norm_conj, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    norm_pow, norm_pow, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at l
  have o : ⟪a • gridJ physicalJ x,b • x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, z, mul_zero, mul_zero]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o, ← sq, ← sq,
    norm_smul, norm_smul,
    mul_pow, mul_pow, l, add_mul]

/-- A single singular value on both neutral columns, even if it vanishes. -/
theorem neutral_scalar [NeZero n] (T : Fields n →ₗ[ℂ] Fields n)
    (comm : ∀ v, T (gridJ physicalJ v) = gridJ physicalJ (T v))
    (i : Fin 2) (w : Fields n) (hw : w ∈ trialMinus n) :
    ‖T w‖ = ‖T (initial n i)‖ * ‖w‖ := by
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hw
  change (∑ i, c i • initial n i) = w at hc
  have q : ‖T (initial n i)‖^2 = ‖T (initial n 1)‖^2 := by
    fin_cases i
    · change ‖T (initial n 0)‖^2 = _
      rw [← initial_pair, comm]
      simpa using pair_energy (T (initial n 1)) 1 0
    · rfl
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, q, ← hc, Fin.sum_univ_two, ← initial_pair, map_add, map_smul, map_smul,
    comm, pair_energy, pair_energy, initial, unit_opposite, one_pow, mul_one, mul_comm]

/-- The original graph induces an equivariant two-column map. -/
theorem receiver_scalar [NeZero n] (d : Band U B) (i : Fin 2)
    (w : Fields n) (hw : w ∈ trialMinus n) :
    let F := occupied d.F
    let L := receiver (physicalPlus n) F (trialMinus n)
    ‖pr L (pr F w)‖ = ‖pr L (pr F (initial n i))‖ * ‖w‖ := by
  let F := occupied d.F
  let L := receiver (physicalPlus n) F (trialMinus n)
  obtain ⟨_,ran,_,_⟩ := band_graph d
  have hf : ∀ v ∈ F, gridJ physicalJ v ∈ F := by
    unfold F
    rw [ran]
    rintro _ ⟨u,rfl⟩
    exact ⟨_, d.transport u⟩
  have hl : ∀ v ∈ L, gridJ physicalJ v ∈ L := by
    rintro x ⟨hx,hp⟩
    exact ⟨paired_orthogonal (F ⊓ (trialMinus n)ᗮ) (fun y hy =>
      ⟨hf y hy.1, neutral_complement y hy.2⟩) _ hx, pair_plus x hp⟩
  apply neutral_scalar ((pr L).comp (pr F)) _ i w hw
  intro x
  change pr L (pr F (gridJ physicalJ x)) = gridJ physicalJ (pr L (pr F x))
  rw [show pr F (gridJ physicalJ x) = gridJ physicalJ (pr F x) from paired_projection _ hf _]
  exact paired_projection _ hl _

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.initial_in
#print axioms XuGap.Sprint78.initial_pair
#print axioms XuGap.Sprint78.neutral_complement
#print axioms XuGap.Sprint78.pair_energy
#print axioms XuGap.Sprint78.neutral_scalar
#print axioms XuGap.Sprint78.receiver_scalar

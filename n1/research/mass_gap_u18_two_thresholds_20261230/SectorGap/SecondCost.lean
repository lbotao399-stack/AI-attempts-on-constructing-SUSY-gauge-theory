import SectorGap.ClosedMomentum

/-!
# Iterated charge cost

Commuting the Hamiltonian once and using the four squared charges
identifies the exact second energy moment. All products in the
calculation are on the smooth invariant domain.
-/

noncomputable section
open Filter XuGap
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology

namespace SectorGap.Charges
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {D : Submodule ℂ H} (G : Superalgebra D)

theorem two_squares (i : Fin 2) :
    axis G i 1 * axis G i 1 + axis G i Complex.I * axis G i Complex.I =
      (2:ℂ) • (G.Q i * G.bar i + G.bar i * G.Q i) := by
  rw [two_smul ℂ]
  simp only [axis,map_one,one_smul,Complex.conj_I,neg_smul,add_mul,mul_add,
    neg_mul,mul_neg,neg_neg,smul_mul_assoc,mul_smul_comm,smul_add,smul_neg,
    smul_smul,Complex.I_mul_I]
  abel

theorem sum_squares :
    (∑ i, (axis G i 1 * axis G i 1 + axis G i Complex.I * axis G i Complex.I)) =
      (8:ℂ) • G.P 0 := by
  simp only [two_squares,← Finset.smul_sum,G.trace,smul_smul]
  norm_num

theorem commute_time (i : Fin 2) (z : ℂ) :
    Commute (G.P 0) (axis G i z) := by
  change _ * _ = _ * _
  simp only [axis,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    (G.commQ 0 i).eq,(G.commBar 0 i).eq]

theorem move_axis (i : Fin 2) (z : ℂ) (v : D) :
    ⟪axis G i z v,G.P 0 (axis G i z v)⟫_ℂ =
      ⟪(axis G i z * axis G i z) v,G.P 0 v⟫_ℂ := by
  rw [← Module.End.mul_apply (G.P 0), (commute_time G i z).eq, Module.End.mul_apply]
  exact (symmetric G i z (axis G i z v) (G.P 0 v)).symm

theorem second (v : D) :
    (∑ i, ((⟪axis G i 1 v,G.P 0 (axis G i 1 v)⟫_ℂ).re +
      (⟪axis G i Complex.I v,G.P 0 (axis G i Complex.I v)⟫_ℂ).re)) =
      8 * ‖G.P 0 v‖^2 := by
  rw [Fin.sum_univ_two]
  simp only [move_axis,← Complex.add_re,← inner_add_left,← LinearMap.add_apply]
  have e := sum_squares G
  rw [Fin.sum_univ_two] at e
  rw [e,LinearMap.smul_apply,inner_smul_left]
  simp
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

variable [CompleteSpace H] {S : JointSpectrum H}
  {L ι : Type} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)

def total (y : Fin 2 → Bool → ℝ) := ∑ i, (y i false + y i true)

theorem part_le (y : Fin 2 → Bool → ℝ) (pos : ∀ i b, 0 ≤ y i b) (i : Fin 2) (b : Bool) :
    y i b ≤ total y := by
  have h : y i b ≤ y i false + y i true := by
    cases b
    · exact le_add_of_nonneg_right (pos _ _)
    · exact le_add_of_nonneg_left (pos _ _)
  exact h.trans (Finset.single_le_sum (f := fun i => y i false + y i true)
    (fun i _ => add_nonneg (pos i _) (pos i _)) (Finset.mem_univ i))

theorem second_at_cut {x : H} {y : Fin 2 → Bool → H} (g : Graph X x y) (n : ℕ) :
    total (fun i b => 8 * cutEnergy X n (y i b)) =
      64 * ‖X.fields.susy.P 0 (cutVector X n x)‖^2 := by
  have eq (i b) : cutVector X n (y i b) =
      axis X.fields.susy i (phase b) (cutVector X n x) :=
    Subtype.ext (restrict X g n i b).symm
  simp only [total,cutEnergy,eq,phase,Bool.false_eq_true,if_false,if_true,
    ← mul_add,← Finset.mul_sum,second]
  ring

theorem first_of_time {x : H} (a : x ∈ (translationOp X 0)†.domain) :
    ∃ y, Graph X x y := by
  obtain ⟨B,h⟩ := (criterion X 0 x).mp a
  refine (domain X x).mpr ⟨‖x‖ * B, fun n => ?_⟩
  let v := cutVector X n x
  exact (Complex.re_le_norm _).trans
    ((norm_inner_le_norm (𝕜 := ℂ) v (X.fields.susy.P 0 v)).trans
      (mul_le_mul (X.energy.core_contract (Nat.cast_nonneg n) x)
        (h n) (norm_nonneg _) (norm_nonneg _)))

end SectorGap.Charges

#print axioms SectorGap.Charges.two_squares
#print axioms SectorGap.Charges.sum_squares
#print axioms SectorGap.Charges.commute_time
#print axioms SectorGap.Charges.move_axis
#print axioms SectorGap.Charges.second
#print axioms SectorGap.Charges.part_le
#print axioms SectorGap.Charges.second_at_cut
#print axioms SectorGap.Charges.first_of_time

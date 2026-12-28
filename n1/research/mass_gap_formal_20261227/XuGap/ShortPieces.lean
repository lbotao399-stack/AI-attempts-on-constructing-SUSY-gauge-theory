import XuGap.ShortExpansion

/-!
# Finite coefficients and the region of validity of the short expansion
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) {b c : ℝ} {m n : ℕ}
variable {S} {M : ℝ → ℝ → H →L[ℂ] H} {T : ℝ}
variable (A : ShortExpansion S M)

def ShortExpansion.sumAt (k : ℕ) (t : ℝ) :=
  ∑ i, A.c i t • S.lower (k-A.order) (A.O i)

theorem ShortExpansion.lower_raw (k : ℕ) (t : ℝ) :
    S.lower (k-A.order) (A.raw t) =
      A.sumAt k t + S.lower (k-A.order) (A.R t) := by
  simp only [raw,sumAt,map_add,map_sum,map_smul]

theorem ShortExpansion.sum_meas (k : ℕ) :
    AEStronglyMeasurable (A.sumAt k) (volume.restrict (Ioi 0)) :=
  Finset.aestronglyMeasurable_sum (f := fun i t =>
    A.c i t • S.lower (k-A.order) (A.O i)) _ (fun i _ => (A.c_meas i).smul_const _)

theorem ShortExpansion.sum_int (k : ℕ) (ht : 0 ≤ T) :
    IntegrableOn (A.sumAt k) (Ioc 0 T) volume := by
  apply integrable_finset_sum Finset.univ (f := fun i t =>
    A.c i t • S.lower (k-A.order) (A.O i))
  intro i _
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (A.local_c i T ht)).smul_const _

theorem ShortExpansion.small :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ‖A.R t‖ ≤ 1 ∧
      ∀ c, 0 < c → S.restore A.order (A.raw t) c = M c (-t) := by
  obtain ⟨C,δ,hd,h⟩ := A.decay
  have w : Tendsto (fun t : ℝ => -δ * t) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hd)).mpr tendsto_id
  have a := (Real.tendsto_exp_atBot.comp w).const_mul C
  rw [mul_zero] at a
  obtain ⟨T,g⟩ := eventually_atTop.mp ((h.and (a.eventually (gt_mem_nhds zero_lt_one))).and A.near)
  refine ⟨max T 0,le_max_right _ _,fun t ht => ?_⟩
  obtain ⟨⟨h₀,h₁⟩,v⟩ := g t ((le_max_left _ _).trans ht)
  exact ⟨h₀.trans h₁.le,v⟩

#print axioms XuGap.ShortExpansion.lower_raw
#print axioms XuGap.ShortExpansion.sum_meas
#print axioms XuGap.ShortExpansion.sum_int
#print axioms XuGap.ShortExpansion.small

end XuGap

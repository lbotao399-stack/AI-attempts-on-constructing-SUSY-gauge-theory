import PatchGap.Minimize

/-! Existence and uniqueness of the protected rooted frame, including the repeated order occurrences and the original normalized trace objective. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open Filter Topology
open scoped ContDiff
open ActualU1GaugeAdmissionU01
variable {S : Type} [Fintype S]

theorem attain (r : S) : ∀ᶠ M : Pairs S in 𝓝 0, paired M →
    frame r M r = 1 ∧ minimal M (frame r M) ∧
    ∀ h, h r = 1 → minimal M h → h = frame r M := by
  filter_upwards [match_min r] with M e p
  obtain ⟨h,b,d⟩ := rooted_min r M
  exact ⟨by rw [e h b d p,b],by rw [e h b d p]; exact d,
    fun k a y => (e k a y p).symm⟩

variable {J : Type} [Fintype J]

def aggregate (w : J → ℝ) (A : S → S → J → Mat2) : Pairs S :=
  fun x y => (∑ j, w j • A x y j) - 1

theorem average_energy (h : S → SU2) (w : J → ℝ) (hw : ∑ j, w j = 1)
    (A : S → S → J → Mat2) :
    energy (aggregate w A) h =
    (∑ x, ∑ y, ∑ j, w j * (1 - scalar (wrap (h x) (h y) (A x y j)))) /
      (Fintype.card S : ℝ)^2 := by
  have d (x y : S) : dressed (aggregate w A) h x y =
      ∑ j, w j • wrap (h x) (h y) (A x y j) := by
    simp only [dressed,aggregate,add_sub_cancel,wrap,Finset.mul_sum,Finset.sum_mul,
      mul_smul_comm,smul_mul_assoc]
  simp only [energy,d,map_sum,map_smul,smul_eq_mul,mul_sub,mul_one,Finset.sum_sub_distrib,hw]

omit [Fintype S] in
theorem pair_order {w : J → ℝ} {A : S → S → J → Mat2}
    (rev : J ≃ J) (weight : ∀ j, w (rev j) = w j)
    (flip : ∀ x y j, A y x (rev j) = star (A x y j)) :
    paired (aggregate w A) := by
  intro x y
  rw [aggregate,aggregate,← Equiv.sum_comp rev (fun j => w j • A y x j)]
  simp only [weight,flip,star_sub,star_sum,star_smul,star_trivial,star_one]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.attain
#print axioms XuGap.PatchGap.aggregate
#print axioms XuGap.PatchGap.average_energy
#print axioms XuGap.PatchGap.pair_order

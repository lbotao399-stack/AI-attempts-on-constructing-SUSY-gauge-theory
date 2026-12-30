import ScalarCentering.Children
import ScalarCentering.Blocks
import ScalarCentering.Rate

namespace ScalarCentering

variable {X : Box} {N s t : ℕ}

noncomputable def weights (X : Box) (γ : ℝ) (j : ℕ) :=
  X.a j ^ 3 * pace X.L (-γ) j

/-- The scalar read multiplied by the prescribed one-root size. The probe
annihilates constants, so centering does not change it. -/
noncomputable def charge (X : Box) (ε : ℝ) (f : Point → ℝ) (t : ℕ) :=
  price X.L 1 ε t * probe X t (gridSum (X.n t) (X.a t) f) / X.a t ^ 4

theorem charge_value (hL : 3 ∣ X.L) (ht : t < N) (ε γ : ℝ) :
    charge X ε (modes X N (weights X γ)) t =
      X.side ^ 4 / X.h ^ 2 * pace X.L (1/10 + ε - γ) t := by
  rw [charge, probe, child_identity, one_block hL ht, weights]
  have ha := (spacing X t).1
  have he := price_identity (ratio_pos X) X.hpos 1 ε γ 1 t
  unfold majorant at he
  calc
    _ = (price X.L 1 ε t *
        ((1 * pace X.L (-γ) t * X.a t ^ 2) * (2 * resolution X.L t)) /
        X.a t ^ 4) * (X.side ^ 4 / 2) := by
          rw [show (X.a t)⁻¹ * resolution X.L t *
              (X.a t ^ 3 * pace X.L (-γ) t * X.side ^ 4) =
            resolution X.L t * X.a t ^ 2 * pace X.L (-γ) t * X.side ^ 4 by
              field_simp
              ring]
          ring
    _ = _ := by
      unfold Box.a
      rw [he]
      ring

/-- Linear growth in the number of retained scales, with the same profile
used for every term of a given finite sum. -/
theorem endpoint_sum (hL : 3 ∣ X.L) (s N : ℕ) (ε : ℝ) :
    ∑ t ∈ Finset.Ico s N, charge X ε (modes X N (weights X (1/10 + ε))) t =
      ((N - s : ℕ) : ℝ) * (X.side^4 / X.h^2) := by
  have he (t : ℕ) (ht : t ∈ Finset.Ico s N) :
      charge X ε (modes X N (weights X (1/10 + ε))) t = X.side^4 / X.h^2 := by
    rw [charge_value hL (Finset.mem_Ico.mp ht).2]
    simp [pace]
  rw [Finset.sum_congr rfl he, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

end ScalarCentering

#print axioms ScalarCentering.charge_value
#print axioms ScalarCentering.endpoint_sum

import XuGap.Sprint103CommonVacuum

/-! Tail estimate on the change of the connected reading, on a single
integrated numerator M. An additive extraction may include the inverse
external degree, so no factor depending on the volume or the degree of
the complete marked polynomial enters through the common denominator. -/
noncomputable section
namespace XuGap.Sprint103
open Finset
variable {A I F : Type*} [CommRing A] [NormedAddCommGroup F]

/-- S lists the positive-degree monomials of the selected UV scalar terms
after collecting each scale. The location estimate concerns these terms
alone. Nothing is assumed about a bound on the size of Q, z or M. -/
theorem connected_tail {L ε j P D B T : ℝ} {N k m : ℕ} {c : Costs}
    (hL : 1 < L) (hT : 0 ≤ T) (h : Chain c N (L^(-ε)) j P D B)
    (hg : 0 < gain ε k m) (d : ℕ)
    (E : A →+ A) (rule : ∀ x y, E (x*y) = E x * y + x * E y)
    (w : I → A) (S : Finset I) (hw : ∀ i ∈ S, w i * w i = 0)
    (he : ∀ i ∈ S, E (w i) * w i = 0)
    {M Q Z z : A} (hm : M * Q = 1) (hz : Z * z = 1)
    (read : A →+ F) (level : I → ℕ) (placed : ∀ i ∈ S, level i ∈ Ico d N)
    (loc : ∀ s ∈ Ico d N, ∑ i ∈ S with level i = s, ‖read (E (w i))‖ ≤
      T * ((L^s)^4 * ((L^(-(9/10 : ℝ)))^s)^m * ((L^(-slope ε))^s)^k) * c.W s) :
    ‖read (E (factor w S * (M*z)) * (undo w S * (Q*Z))) -
        read (E (M*z) * (Q*Z))‖ ≤
      T * charge j P D B * ((L^(-gain ε k m))^d / (1 - L^(-gain ε k m))) := by
  rw [← map_sub, (same_vacuum E rule w S hw he hm hz).2, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_fiberwise_of_maps_to placed (fun i => ‖read (E (w i))‖)]
  let bill := fun s : ℕ =>
    T * ((L^s)^4 * ((L^(-(9/10 : ℝ)))^s)^m * ((L^(-slope ε))^s)^k) * c.W s
  exact (sum_le_sum loc).trans (physical_tail hL hT h hg d bill (fun _ _ => le_rfl))

end XuGap.Sprint103
end

#print axioms XuGap.Sprint103.connected_tail

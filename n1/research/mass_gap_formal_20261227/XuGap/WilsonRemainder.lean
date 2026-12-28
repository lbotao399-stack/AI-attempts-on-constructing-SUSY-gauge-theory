import XuGap.WilsonExchange

/-!
# A positive reference operator for each Wilson cross term

For each pair the reference term is half a squared mixed
forward difference. Its coefficient does not depend on volume.
The error has norm at most five times the plaquette error.
-/

noncomputable section
open scoped Matrix.L2OpNorm
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)
  {i j : Fin 4} {e : ℝ}

def SpinTransport.mixedDiff (i j : Fin 4) : CBlock S :=
  (1 - F.step j) * (1 - F.step i)

def SpinTransport.reference (i j : Fin 4) : CBlock S :=
  (1/2 : ℝ) • (star (F.mixedDiff i j) * F.mixedDiff i j)

theorem SpinTransport.reference_eq (i j : Fin 4) :
    F.reference i j = star (1 - F.step i) * F.second j * (1 - F.step i) := by
  rw [SpinTransport.reference, SpinTransport.mixedDiff, star_mul, F.second_factor,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  simp only [mul_assoc]

theorem SpinTransport.pair_identity (h : i ≠ j) :
    F.pair i j = F.second i * F.second j + F.second j * F.second i +
      F.spin j * (F.second i * F.first j - F.first j * F.second i) +
      F.spin i * (F.second j * F.first i - F.first i * F.second j) -
      (F.spin i * F.spin j) * (F.first i * F.first j - F.first j * F.first i) := by
  have m (k l) : F.second k * (F.spin l * F.first l) =
      F.spin l * (F.second k * F.first l) := by
    rw [← mul_assoc, (F.second_comm (F.step_spin k l)).eq, mul_assoc]
  have n (k l) : F.spin k * F.first k * (F.spin l * F.first l) =
      F.spin k * F.spin l * (F.first k * F.first l) := by
    rw [mul_assoc, ← mul_assoc (F.first k), (F.first_comm (F.step_spin k l)).eq]
    simp only [mul_assoc]
  rw [SpinTransport.pair, F.direction_star, F.direction_star,
    SpinTransport.direction, SpinTransport.direction]
  simp only [sub_mul, mul_add, m, n, F.spin_exchange h.symm, neg_mul, mul_sub]
  simp only [mul_assoc]
  abel

theorem five_norm_bound {A B C D : CBlock S}
    (ha : ‖A‖ ≤ 2 * e) (hb : ‖B‖ ≤ e) (hc : ‖C‖ ≤ e) (hd : ‖D‖ ≤ e) :
    ‖A + B + C - D‖ ≤ 5 * e := by
  linarith [norm_add_le A B, norm_add_le (A + B) C, norm_sub_le (A + B + C) D]

theorem SpinTransport.pair_error [Nonempty S] (hne : i ≠ j)
    (ht : exchangeBound (F.step i) (F.step j) e) :
    ‖F.pair i j - F.reference i j‖ ≤ 5 * e := by
  have h₁ := F.exchange_second ht.symm
  have h₂ := F.exchange_first ht.symm
  have h₃ := F.exchange_first ht
  rw [F.pair_identity hne, F.reference_eq,
    show ∀ a b c d z : CBlock S, a + b + c - d - z = (a - z) + b + c - d by intros; abel]
  apply five_norm_bound
  · exact F.second_exchange_error h₁.symm
  · rw [CStarRing.norm_mem_unitary_mul _ (F.spin_unitary j)]
    exact F.exchange_second h₂.symm
  · rw [CStarRing.norm_mem_unitary_mul _ (F.spin_unitary i)]
    exact F.exchange_second h₃.symm
  · rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ (F.spin_unitary i),
      CStarRing.norm_mem_unitary_mul _ (F.spin_unitary j)]
    exact F.exchange_first h₂.symm

def SpinTransport.squareReference : CBlock S :=
  1 + (F.reference 0 1 + F.reference 0 2 + F.reference 0 3 +
    F.reference 1 2 + F.reference 1 3 + F.reference 2 3)

theorem SpinTransport.square_error [Nonempty S]
    (h : ∀ i j, i ≠ j → exchangeBound (F.step i) (F.step j) e) :
    ‖F.kernel * F.kernel - F.squareReference‖ ≤ 30 * e := by
  have he (i j) (hne : i ≠ j) := F.pair_error hne (h i j hne)
  rw [F.six_faces, SpinTransport.squareReference, add_sub_add_left_eq_sub]
  simp only [add_sub_add_comm]
  refine le_trans ?_ (le_of_eq (show 5*e + 5*e + 5*e + 5*e + 5*e + 5*e = 30*e by ring))
  apply (norm_add_le ..).trans
  refine add_le_add ?_ (he 2 3 (by decide))
  apply (norm_add_le ..).trans
  refine add_le_add ?_ (he 1 3 (by decide))
  apply (norm_add_le ..).trans
  refine add_le_add ?_ (he 1 2 (by decide))
  apply (norm_add_le ..).trans
  refine add_le_add ?_ (he 0 3 (by decide))
  exact (norm_add_le ..).trans (add_le_add (he 0 1 (by decide)) (he 0 2 (by decide)))

end XuGap

#print axioms XuGap.SpinTransport.reference_eq
#print axioms XuGap.SpinTransport.pair_identity
#print axioms XuGap.five_norm_bound
#print axioms XuGap.SpinTransport.pair_error
#print axioms XuGap.SpinTransport.square_error

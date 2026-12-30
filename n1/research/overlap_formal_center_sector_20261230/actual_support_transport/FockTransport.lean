import LinkSigns

/-! Change of one-particle coordinates on the original full Fock wave.
The top law includes the determinant of the row map and applies before
normalization, including at singular mass and for both source orders. -/
set_option autoImplicit false
noncomputable section
open YM.CF YM.CF.Fock Majorana1655
open scoped Matrix
namespace Actual1655.Transport

variable {I : Type} [LinearOrder I] [Fintype I]

theorem signed_action (A : Op (Finset I)) (b : Bool) (v : Wave I) :
    acts A (signed b v) = signed b (acts A v) := by
  cases b
  · rfl
  · exact map_neg (acts A) v

theorem row_action (W : Op I) (r : I → ℂ) (v : Wave I) :
    acts (quant W) (acts (create (WithLp.toLp 2 r)) v) =
      acts (create (WithLp.toLp 2 (W *ᵥ r))) (acts (quant W) v) := by
  rw [← act_mul, quant_create, act_mul]
  rfl

theorem wave (left : Bool) (W M : Op I) (rs : List (I → ℂ)) :
    inserted left (W * M * Wᵀ) (rs.map (fun r => W *ᵥ r)) =
      acts (quant W) (inserted left M rs) := by
  induction rs with
  | nil => exact (pair_cov W M).symm
  | cons r rs ih =>
    rw [List.map_cons, inserted, inserted, List.length_map, ih, signed_action, row_action]

theorem volume_action (W : Op I) (v : Wave I) :
    (acts (quant W) v).ofLp Finset.univ = W.det * v.ofLp Finset.univ := by
  rw [act_at]
  change ∑ s, quant W Finset.univ s * v.ofLp s = _
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [volume]
  · intro s _ ne
    have h : (Finset.univ : Finset I).card ≠ s.card := by
      intro e
      exact ne (Finset.eq_univ_of_card s (e.symm.trans Finset.card_univ))
    rw [quant_grade W _ _ h, zero_mul]

theorem top (left : Bool) (W M : Op I) (rs : List (I → ℂ)) :
    (inserted left (W * M * Wᵀ) (rs.map (fun r => W *ᵥ r))).ofLp Finset.univ =
      W.det * (inserted left M rs).ofLp Finset.univ := by
  rw [wave, volume_action]

theorem top_one (left : Bool) (W : Op I) (det : W.det = 1) (M : Op I)
    (rs : List (I → ℂ)) :
    (inserted left (W * M * Wᵀ) (rs.map (fun r => W *ᵥ r))).ofLp Finset.univ =
      (inserted left M rs).ofLp Finset.univ := by
  rw [top, det, one_mul]

theorem top_unitary (left : Bool) (W : UNI I) (det : W.val.det = 1) (M : Op I)
    (rs : List (I → ℂ)) :
    (inserted left (W.val * M * W.valᵀ) (rs.map (fun r => W.val *ᵥ r))).ofLp Finset.univ =
      (inserted left M rs).ofLp Finset.univ :=
  top_one left W.val det M rs

#print axioms signed_action
#print axioms row_action
#print axioms wave
#print axioms volume_action
#print axioms top
#print axioms top_one
#print axioms top_unitary


/- Pointwise polynomial equality suffices to compare every coefficient.
A finite induction in the basis m^j (1-m)^(d-j) removes any need for
inverse Pfaffians or even an invertible one-particle map. -/

def mix (d : ℕ) (f : ℕ → ℂ) (m : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d+1), f j * (m^j * (1-m)^(d-j))

theorem mix_zero (d : ℕ) (f : ℕ → ℂ) : mix d f 0 = f 0 := by
  rw [mix, Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro j _ hj
    simp [zero_pow hj]

theorem mix_step (d : ℕ) (f : ℕ → ℂ) (m : ℂ) :
    mix (d+1) f m = m * mix d (up f) m + f 0 * (1-m)^(d+1) := by
  rw [mix,Finset.sum_range_succ',mix,Finset.mul_sum]
  simp only [Nat.sub_zero,pow_zero,one_mul]
  refine congrArg (· + f 0 * (1-m)^(d+1)) ?_
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.succ_sub_succ_eq_sub,up,pow_succ]
  ring

theorem mix_cont (d : ℕ) (f : ℕ → ℂ) : Continuous (mix d f) := by
  unfold mix
  apply continuous_finsetSum
  intro j _
  fun_prop

theorem mix_unique (d : ℕ) (f g : ℕ → ℂ) (h : mix d f = mix d g) :
    ∀ j ≤ d, f j = g j := by
  induction d generalizing f g with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact (mix_zero 0 f).symm.trans ((congrFun h 0).trans (mix_zero 0 g))
  | succ d ih =>
    have h0 := (mix_zero _ f).symm.trans ((congrFun h 0).trans (mix_zero _ g))
    have ht : mix d (up f) = mix d (up g) := by
      apply Continuous.ext_on (dense_compl_singleton 0) (mix_cont d _) (mix_cont d _)
      intro m hm
      have hs := congrFun h m
      rw [mix_step,mix_step,h0] at hs
      exact mul_left_cancel₀ (show m ≠ 0 from hm) (add_right_cancel hs)
    rintro (_ | j) hj
    · exact h0
    · exact ih _ _ ht j (by omega)

theorem all_tests {d : ℕ} (p q : Expansion ℂ d) (c : ℂ)
    (same : ∀ m, rawPolynomial p m = c * rawPolynomial q m) (g : ℕ → ℂ) :
    saturation p g = c * saturation q g := by
  let a := fun j => saturation p (unitAt j)
  let b := fun j => c * saturation q (unitAt j)
  have hm : mix d a = mix d b := by
    funext m
    change rawPolynomial p m = _
    rw [same,rawPolynomial,Finset.mul_sum,mix]
    exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [saturation_finite, saturation_finite q, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← mul_assoc]
  exact congrArg (· * g j) (mix_unique d a b hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

omit [LinearOrder I] in
theorem congruence_skew (W A : Op I) (sk : Aᵀ = -A) :
    (W * A * Wᵀ)ᵀ = -(W * A * Wᵀ) := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul,sk,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]

omit [LinearOrder I] in
theorem affine_map (W A C : Op I) (m : ℂ) :
    affine (W * A * Wᵀ) (W * C * Wᵀ) m = W * affine A C m * Wᵀ := by
  have lin (P Q : Op I) : affine P Q m = P + m • (Q-P) := by
    ext i j
    simp only [affine,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.sub_apply,smul_eq_mul,mul_comm m]
  rw [lin,lin,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sub,Matrix.add_mul,
      Matrix.smul_mul,Matrix.sub_mul]

theorem saturation_map (left : Bool) (W A C : Op I) (hA : Aᵀ = -A) (hC : Cᵀ = -C)
    (d : ℕ) (rs : List (I → ℂ)) (xs : List I) (h : increasing xs)
    (size : xs.length = 2*d + rs.length) (full : xs.toFinset = Finset.univ)
    (g : ℕ → ℂ) :
    saturation (numerator left (W * A * Wᵀ) (W * C * Wᵀ) d
      (rs.map (fun r => W *ᵥ r)) xs) g =
      W.det * saturation (numerator left A C d rs xs) g := by
  apply all_tests
  intro m
  have sz : xs.length = 2*d + (rs.map (fun r => W *ᵥ r)).length := by
    rw [List.length_map,size]
  rw [← asPolynomial,← asPolynomial,
    ← original_ordered _ _ (congruence_skew W A hA) (congruence_skew W C hC) m left d _ xs h sz,
    ← original_ordered _ _ hA hC m left d rs xs h size, full, affine_map, top]

theorem mass_map (left : Bool) (W A C : Op I) (hA : Aᵀ = -A) (hC : Cᵀ = -C)
    (d : ℕ) (rs : List (I → ℂ)) (xs : List I) (h : increasing xs)
    (size : xs.length = 2*d + rs.length) (full : xs.toFinset = Finset.univ)
    (g : ℕ → ℂ) :
    mass (numerator left (W * A * Wᵀ) (W * C * Wᵀ) d
      (rs.map (fun r => W *ᵥ r)) xs) g =
      W.det * mass (numerator left A C d rs xs) g := by
  rw [mass_transform complexLaws.toLaws, mass_transform complexLaws.toLaws]
  exact saturation_map left W A C hA hC d rs xs h size full _

#print axioms mix_zero
#print axioms mix_step
#print axioms mix_cont
#print axioms mix_unique
#print axioms all_tests
#print axioms congruence_skew
#print axioms affine_map
#print axioms saturation_map
#print axioms mass_map
/-- The two independently ordered vacuum signs determine the full
determinant directly, irrespective of the sign used for a single color block. -/
theorem orientation_det {v : ℕ} (n : ℕ) (size : v = (2*n)^4) (W : Op (Slots v))
    (basis : W * blockCharge true v * Wᵀ = blockCharge false v) : W.det = 1 := by
  subst v
  have eq := top false W (blockCharge true ((2*n)^4)) []
  change pf (W * blockCharge true ((2*n)^4) * Wᵀ) Finset.univ =
    W.det * pf (blockCharge true ((2*n)^4)) Finset.univ at eq
  rw [basis,original_block false n,original_block true n,mul_one] at eq
  exact eq.symm

open YM YM.Lattice YM.CF.SU YM.CF.Lat Actual1655.Physical

set_option maxRecDepth 6000 in
/-- Original AP-lattice coefficients under any charge-compatible row map.
The matrix W acts on columns of coefficients. Its use on the two slots of
the skew form gives a congruence with transpose, never conjugate transpose. -/
theorem lattice_tests {N : Side} (U : Bkg N) (h : PlaqBound matter U (1/60))
    (n : ℕ) (even : N.val = 2*n) (e : Site N ≃ Fin (N.val^4))
    (W : Op (Slots (N.val^4)))
    (basis : W * blockCharge true (N.val^4) * Wᵀ = blockCharge false (N.val^4))
    (rows : List (Model N → ℂ)) (left : Bool) (d : ℕ)
    (size : 12*N.val^4 = 2*d + rows.length) (g : ℕ → ℂ) :
    let p := numerator left (W * startMatrix e U * Wᵀ) (blockCharge false (N.val^4))
      d ((pullRows e rows).map (fun r => W *ᵥ r)) (ascending (N.val^4))
    let q := numerator left (startMatrix e U) (endMatrix e U) d
      (pullRows e rows) (ascending (N.val^4))
    saturation p g = saturation q g ∧ mass p g = mass q g := by
  have det := orientation_det n (show N.val^4 = (2*n)^4 by rw [even]) W basis
  have charge : W * endMatrix e U * Wᵀ = blockCharge false (N.val^4) := by
    rw [endMatrix,pull_charge,basis]
  have len : (ascending (N.val^4)).length = 2*d + (pullRows e rows).length := by
    rw [ascending_len,size,pullRows,List.length_map]
  have sk : (startMatrix e U)ᵀ = -startMatrix e U := pull_skew e (actual_skew U h)
  have sa := saturation_map left W _ _ sk (end_skew e U) d (pullRows e rows)
    (ascending (N.val^4)) (slotAt_increasing _) len (slotAt_full _) g
  have ma := mass_map left W _ _ sk (end_skew e U) d (pullRows e rows)
    (ascending (N.val^4)) (slotAt_increasing _) len (slotAt_full _) g
  rw [charge,det,one_mul] at sa ma
  exact ⟨sa,ma⟩

#print axioms orientation_det
#print axioms lattice_tests
end Actual1655.Transport

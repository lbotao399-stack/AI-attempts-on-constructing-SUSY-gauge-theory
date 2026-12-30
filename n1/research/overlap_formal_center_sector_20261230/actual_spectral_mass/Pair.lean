import Coefficients

/-! Finite spectral regrouping on the half-overlap circle.
Conjugation acts on eigenvalues alone. The mass can be complex.
The square identity leaves determination of an oriented Pfaffian sign to the client. -/
set_option autoImplicit false
noncomputable section
namespace Actual1655.Spectral

variable {I : Type} [Fintype I]

def multiplicity (z : I → ℂ) (a : ℂ) : ℕ :=
  (Finset.univ.filter (fun i => z i = a)).card

/-- A single representative of each nonreal conjugate pair. -/
def upper (z : I → ℂ) : Finset ℂ :=
  (Finset.univ.image z).filter (fun a => 0 < a.im)

def q (a : ℂ) : ℝ := Complex.normSq a

def paired (z : I → ℂ) (m : ℂ) : ℂ :=
  m ^ (multiplicity z 0 / 2) * ∏ a ∈ upper z,
    ((q a : ℂ) + (1 - (q a : ℂ)) * m^2) ^ (multiplicity z a / 2)

theorem multiplicity_pos (z : I → ℂ) (a : ℂ) :
    0 < multiplicity z a ↔ ∃ i, z i = a := by
  simp [multiplicity, Finset.card_pos, Finset.Nonempty]

theorem mem_upper (z : I → ℂ) (a : ℂ) :
    a ∈ upper z ↔ 0 < multiplicity z a ∧ 0 < a.im := by
  simp [upper, multiplicity_pos]

theorem upper_circle (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    {a : ℂ} (ha : a ∈ upper z) : a.re = Complex.normSq a := by
  obtain ⟨i, rfl⟩ := (multiplicity_pos z a).mp ((mem_upper z a).mp ha).1
  exact hcir i

theorem upper_q (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    {a : ℂ} (ha : a ∈ upper z) : 0 < q a ∧ q a < 1 := by
  have hp := ((mem_upper z a).mp ha).2
  have hc := upper_circle z hcir ha
  rw [q, ← hc]
  rw [Complex.normSq_apply] at hc
  constructor
  · nlinarith [mul_pos hp hp]
  · nlinarith [mul_pos hp hp, sq_nonneg (a.re - 1)]

theorem upper_q_ne (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    {a : ℂ} (ha : a ∈ upper z) : (q a : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (upper_q z hcir ha).1.ne'

theorem upper_half_pos (z : I → ℂ) (heven : ∀ a, Even (multiplicity z a))
    {a : ℂ} (ha : a ∈ upper z) : 0 < multiplicity z a / 2 := by
  have hp := ((mem_upper z a).mp ha).1
  have he := Nat.div_mul_cancel (even_iff_two_dvd.mp (heven a))
  omega

theorem circle_real (a : ℂ) (hc : a.re = Complex.normSq a) (hi : a.im = 0) :
    a = 0 ∨ a = 1 := by
  rw [Complex.normSq_apply, hi] at hc
  have : a.re * (a.re - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h | h
  · exact Or.inl (Complex.ext h hi)
  · exact Or.inr (Complex.ext (sub_eq_zero.mp h) hi)

theorem pair_factor (a : ℂ) (hc : a.re = Complex.normSq a) (m : ℂ) :
    (m + (1-m)*a) * (m + (1-m)*star a) =
      (q a : ℂ) + (1 - (q a : ℂ)) * m^2 := by
  calc
    _ = m^2 + m*(1-m)*(a + star a) + (1-m)^2*(a*star a) := by ring
    _ = _ := by
      rw [Complex.star_def, Complex.mul_conj, Complex.add_conj, hc, q]
      push_cast
      ring

/-- Include the two real endpoints even if their fibers are empty. -/
theorem spectral_cover (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) (i : I) :
    z i ∈ insert 0 (insert 1 (upper z ∪ (upper z).image star)) := by
  have hp := (multiplicity_pos z (z i)).mpr ⟨i, rfl⟩
  rcases lt_trichotomy (z i).im 0 with h | h | h
  · have hu : star (z i) ∈ upper z := by
      rw [mem_upper, hconj]
      exact ⟨hp, by simpa [Complex.star_def] using h⟩
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hu, star_star _⟩)))
  · rcases circle_real (z i) (hcir i) h with r | r <;> simp [r]
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ ((mem_upper _ _).mpr ⟨hp, h⟩)))

theorem regroup {M : Type} [CommMonoid M] (z : I → ℂ)
    (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) (f : ℂ → M) :
    (∏ i, f (z i)) = f 0 ^ multiplicity z 0 * (f 1 ^ multiplicity z 1 *
      ∏ a ∈ upper z, (f a * f (star a)) ^ multiplicity z a) := by
  let u := upper z
  let t := insert 0 (insert 1 (u ∪ u.image star))
  have low (a : ℂ) (ha : a ∈ u.image star) : a.im < 0 := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
    simpa [Complex.star_def] using ((mem_upper z b).mp hb).2
  have sep : Disjoint u (u.image star) := by
    exact Finset.disjoint_left.mpr fun a ha hb =>
      (low a hb).not_ge ((mem_upper z a).mp ha).2.le
  have real (a : ℂ) (hi : a.im = 0) : a ∉ u ∪ u.image star := by
    intro h
    rcases Finset.mem_union.mp h with ha | ha
    · exact ((mem_upper z a).mp ha).2.ne' hi
    · exact (low a ha).ne hi
  have h0 : (0 : ℂ) ∉ insert 1 (u ∪ u.image star) := by
    simp only [Finset.mem_insert, zero_ne_one, false_or]
    exact real 0 rfl
  have cov : ∀ i ∈ Finset.univ, z i ∈ t := fun i _ => spectral_cover z hcir hconj i
  calc
    _ = ∏ a ∈ t, ∏ i with z i = a, f (z i) :=
      (Finset.prod_fiberwise_of_maps_to cov (fun i => f (z i))).symm
    _ = ∏ a ∈ t, f a ^ multiplicity z a := by
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [multiplicity, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
    _ = _ := by
      dsimp only [t]
      rw [Finset.prod_insert h0, Finset.prod_insert (real 1 rfl), Finset.prod_union sep,
        Finset.prod_image star_injective.injOn, ← Finset.prod_mul_distrib]
      congr 2
      exact Finset.prod_congr rfl fun a _ => by rw [hconj, mul_pow]

theorem product_paired (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) (m : ℂ) :
    (∏ i, (m + (1 - m) * z i)) = (paired z m)^2 := by
  have hpow (a w : ℂ) : (w ^ (multiplicity z a / 2)) ^ 2 = w ^ multiplicity z a := by
    rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp (heven a))]
  calc
    _ = _ := regroup z hcir hconj (fun a => m + (1-m)*a)
    _ = _ := by
      rw [mul_zero, add_zero, mul_one, add_sub_cancel, one_pow, one_mul, paired, mul_pow,
        hpow, ← Finset.prod_pow]
      congr 1
      exact Finset.prod_congr rfl fun a ha => by
        rw [pair_factor a (upper_circle z hcir ha), hpow]

theorem product_paired_explicit (z : I → ℂ) (hcir : ∀ i, (z i).re = Complex.normSq (z i))
    (heven : ∀ a, Even (multiplicity z a))
    (hconj : ∀ a, multiplicity z (star a) = multiplicity z a) (m : ℂ) :
    (∏ i, (m + (1 - m) * z i)) =
      (m ^ (multiplicity z 0 / 2) * ∏ a ∈ upper z,
        ((q a : ℂ) + (1 - (q a : ℂ)) * m^2) ^ (multiplicity z a / 2))^2 :=
  product_paired z hcir heven hconj m

#print axioms multiplicity_pos
#print axioms mem_upper
#print axioms upper_circle
#print axioms upper_q
#print axioms upper_q_ne
#print axioms upper_half_pos
#print axioms circle_real
#print axioms pair_factor
#print axioms spectral_cover
#print axioms regroup
#print axioms product_paired
#print axioms product_paired_explicit
end Actual1655.Spectral

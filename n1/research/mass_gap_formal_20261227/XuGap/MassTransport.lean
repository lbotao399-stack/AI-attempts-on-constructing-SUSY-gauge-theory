import XuGap.FaceEnergy
import XuGap.CovariantRows

/-!
# Recover the whole mass interval from its low-energy part

The same measure on the same mass interval occurs at every step.
The only cost depending on the boost is its squared matrix growth
times the number of angular bins. No global finiteness of a point
column is needed.
-/
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace XuGap
variable {μ : Measure (ℝ × Spatial)} {q : ℕ} {A r : ℝ}

structure MassTransport (μ : Measure (ℝ × Spatial)) (q : ℕ) (A r : ℝ) : Prop where
  coeff : 1 ≤ A
  finite : μ (futureCap r) ≠ ∞
  row : ∀ s, 0 < s → 3*s ≤ r → ∀ I, MeasurableSet I → ∀ n : ℕ, 0 < n →
    ∀ u : Spatial, ‖u‖ = 1 →
      μ (massRange s I (n*s) ∩ aimedCap n u (3*s)) ≤
        ENNReal.ofReal (A*(n:ℝ)^q * μ.real (massRange s I (3*s)))

theorem range_subset {b c : ℝ} (h : b ≤ c) (s : ℝ) (I : Set ℝ) :
    massRange s I b ⊆ massRange s I c :=
  fun _ hp => ⟨⟨hp.1.1,hp.1.2.trans h⟩,hp.2⟩

theorem MassTransport.shell (T : MassTransport μ q A r) {s : ℝ} (hs : 0 < s)
    (hr : 3*s ≤ r) {I : Set ℝ} (hi : MeasurableSet I) {n : ℕ} (hn : 0 < n) :
    μ (massRange s I (n*s)) ≤ μ (massRange s I (n*s/2)) +
      ENNReal.ofReal (726*A*(n:ℝ)^(q+2)*μ.real (massRange s I (3*s))) := by
  let S (i : FaceBin n) := massRange s I (n*s) ∩ aimedCap n (faceAxis n i) (3*s)
  let a := A*(n:ℝ)^q*μ.real (massRange s I (3*s))
  have ha : 0 ≤ A := zero_le_one.trans T.coeff
  have hm : 0 ≤ μ.real (massRange s I (3*s)) := measureReal_nonneg
  have hp : 0 ≤ a := by unfold a; positivity
  refine (measure_mono (massRange_cover hn hs I)).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl ?_))
  calc
    μ (⋃ i, S i) ≤ ∑ i, μ (S i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : FaceBin n, ENNReal.ofReal a := Finset.sum_le_sum (fun i _ =>
      T.row s hs hr I hi n hn _ (face_unit n i))
    _ = ENNReal.ofReal ((Fintype.card (FaceBin n):ℝ)*a) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hp),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (face_count hn) hp).trans_eq
      (by unfold a; rw [pow_add]; ring))

theorem MassTransport.cover (T : MassTransport μ q A r) {s : ℝ} (hs : 0 < s)
    (hr : 3*s ≤ r) {I : Set ℝ} (hi : MeasurableSet I) (k : ℕ) :
    μ (massRange s I ((2:ℝ)^k*s)) ≤
      ENNReal.ofReal (1452*A*((2:ℝ)^k)^(q+2)*μ.real (massRange s I (3*s))) := by
  have ha := T.coeff
  have hA : 0 ≤ A := zero_le_one.trans ha
  have hm : 0 ≤ μ.real (massRange s I (3*s)) := measureReal_nonneg
  induction k with
  | zero =>
    rw [pow_zero,one_mul,one_pow,mul_one]
    have ht : μ (massRange s I (3*s)) ≠ ∞ := measure_ne_top_of_subset
      (show massRange s I (3*s) ⊆ futureCap r from fun _ hp => ⟨hp.1.1,hp.1.2.trans hr⟩) T.finite
    refine (measure_mono (range_subset (by linarith : s ≤ 3*s) s I)).trans ?_
    exact (ENNReal.ofReal_toReal ht).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left hm (by linarith : 1 ≤ 1452*A)))
  | succ k ih =>
    have hw := T.shell hs hr hi (by positivity : 0 < 2^(k+1))
    push_cast at hw
    rw [show (2:ℝ)^(k+1)*s/2=2^k*s by rw [pow_succ]; ring] at hw
    refine hw.trans ((add_le_add ih le_rfl).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h : 2*((2:ℝ)^k)^(q+2) ≤ ((2:ℝ)^(k+1))^(q+2) := by
      rw [pow_succ' (2:ℝ) k,mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact le_self_pow₀ (by norm_num) (by omega)
    linarith [mul_le_mul_of_nonneg_right h
      (mul_nonneg hA hm)]

#print axioms XuGap.range_subset
#print axioms XuGap.MassTransport.shell
#print axioms XuGap.MassTransport.cover
end XuGap

import ChargeSector

/-! # Summable control of nonzero charge sectors after decreasing the mass

At index 2k, the coefficient support starts at |k|, whether or not the
index is divisible by four. The sum over positive and negative frequencies
therefore costs a geometric series independent of the lattice volume.
-/
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
namespace Paper.Occupied
open MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N)

/-- Axial selection at the frequency used in the discrete Fourier sum. -/
theorem charge_mass_scale (U : GaugeField N) (hu : Regular U)
    {k : ℤ} (hk : latticeIndex cut U = 2*(k:ℂ))
    {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖gluinoIntegral cut U (s*m) 0‖ ≤ s^k.natAbs * ‖gluinoIntegral cut U m 0‖ := by
  rw [massPoly_norm cut U hu (mul_nonneg hs hm), massPoly_norm cut U hu hm,
    Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hz : (massPoly cut U).coeff j = 0
  · simp [hz]
  obtain ⟨l,hl,he⟩ := axial_mass_support cut U hu j hz
  rw [hk] at he
  have he' : 2*k = 2*((j:ℤ) - 2*l) := by exact_mod_cast he
  have hj : k.natAbs ≤ j := by omega
  rw [mul_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs hs1 hj)
    (mul_nonneg (massPoly_nonneg cut U hu j) (pow_nonneg hm j))

private theorem sector_geometric (K : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    ∑ i ∈ Finset.range K, s^(i+1) ≤ s/(1-s) := by
  have h : (∑ i ∈ Finset.range K, s^(i+1)) * (1-s) = s - s^(K+1) := by
    induction K with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ s (n+1)]
      ring
  rw [le_div_iff₀ (sub_pos.mpr hs1), h]
  exact sub_le_self _ (pow_nonneg hs _)

variable {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U)) {m : ℝ} (hm : 0 ≤ m)
include h hm

theorem sector_scale_sum {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    massPartition cut μ (s*m) ≤ zeroSector cut μ m +
      ∑ i ∈ Finset.range (6*N.val^4), s^(i+1) *
        (chargeSector cut μ m ((i+1:ℕ):ℤ) + chargeSector cut μ m (-((i+1:ℕ):ℤ))) := by
  let K := 6*N.val^4
  let F (k : ℤ) (U : GaugeField (N*2)) :=
    if latticeIndex cut (fermionLinks U) = 2*(k:ℂ)
    then ‖gluinoIntegral cut (fermionLinks U) m 0‖ else 0
  let G (i : ℕ) (U : GaugeField (N*2)) :=
    s^(i+1) * (F ((i+1:ℕ):ℤ) U + F (-((i+1:ℕ):ℤ)) U)
  have hi (k : ℤ) (hk : k.natAbs ≤ K) : Integrable (F k) μ :=
    chargeSector_integrable cut h hm k hk
  have h0 := hi 0 (by simp)
  have hg (i : ℕ) (hj : i ∈ Finset.range K) : Integrable (G i) μ := by
    rw [Finset.mem_range] at hj
    exact ((hi ((i+1:ℕ):ℤ) (by omega)).add (hi (-((i+1:ℕ):ℤ)) (by omega))).const_mul _
  have hg' : Integrable (fun U => ∑ i ∈ Finset.range K, G i U) μ :=
    integrable_finsetSum _ hg
  calc
    _ ≤ ∫ U, F 0 U + ∑ i ∈ Finset.range K, G i U ∂μ := by
      refine integral_mono_ae (gluino_mass_integrable cut h (s*m)).norm (h0.add hg') ?_
      filter_upwards [h] with U hu
      have hf (k : ℤ) : 0 ≤ F k U := by
        unfold F
        split
        · exact norm_nonneg _
        · exact le_rfl
      have hgp (i : ℕ) : 0 ≤ G i U :=
        mul_nonneg (pow_nonneg hs _) (add_nonneg (hf _) (hf _))
      obtain ⟨k,hk,he⟩ := axial_frequency cut _ hu
      have ht : ‖gluinoIntegral cut (fermionLinks U) (s*m) 0‖ ≤ s^k.natAbs * F k U := by
        rw [show F k U = ‖gluinoIntegral cut (fermionLinks U) m 0‖ from if_pos he]
        exact charge_mass_scale cut _ hu he hm hs hs1
      by_cases hz : k = 0
      · subst k
        refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ => hgp i)
        simpa using ht
      have hj : k.natAbs - 1 ∈ Finset.range K := by
        rw [Finset.mem_range]
        change k.natAbs ≤ K at hk
        omega
      refine le_add_of_nonneg_of_le (hf 0)
        (le_trans ?_ (Finset.single_le_sum (fun i _ => hgp i) hj))
      unfold G
      rw [show k.natAbs - 1 + 1 = k.natAbs by omega]
      refine ht.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _))
      rcases (show k = (k.natAbs:ℤ) ∨ k = -(k.natAbs:ℤ) by omega) with hp | hn
      · exact (le_of_eq (congrArg (fun l => F l U) hp)).trans (le_add_of_nonneg_right (hf _))
      · exact (le_of_eq (congrArg (fun l => F l U) hn)).trans (le_add_of_nonneg_left (hf _))
    _ = _ := by
      rw [integral_add h0 hg', integral_finsetSum _ hg, ← chargeSector_zero]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i hj => ?_)
      rw [Finset.mem_range] at hj
      unfold G
      rw [integral_const_mul, integral_add (hi ((i+1:ℕ):ℤ) (by omega))
        (hi (-((i+1:ℕ):ℤ)) (by omega))]
      rfl

variable (hb : ∀ k : ℤ, k.natAbs ≤ 6*N.val^4 →
  chargeSector cut μ m k ≤ 2*zeroSector cut μ m)
include hb

theorem sector_scale {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) :
    massPartition cut μ (s*m) ≤ (1 + 4*(s/(1-s))) * zeroSector cut μ m := by
  have hA : 0 ≤ zeroSector cut μ m := by
    apply integral_nonneg
    intro U
    exact ite_nonneg (norm_nonneg _) le_rfl
  refine (sector_scale_sum cut h hm hs hs1.le).trans ?_
  calc
    _ ≤ zeroSector cut μ m + ∑ i ∈ Finset.range (6*N.val^4),
        s^(i+1) * (4 * zeroSector cut μ m) := by
      refine add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_)
      rw [Finset.mem_range] at hi
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs _)
      linarith only [hb ((i+1:ℕ):ℤ) (by omega), hb (-((i+1:ℕ):ℤ)) (by omega)]
    _ ≤ zeroSector cut μ m + (s/(1-s)) * (4 * zeroSector cut μ m) := by
      rw [← Finset.sum_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sector_geometric _ hs hs1)
        (mul_nonneg (by norm_num) hA))
    _ = _ := by ring

theorem sector_scale_half :
    massPartition cut μ (m/2) ≤ 5 * zeroSector cut μ m := by
  have ht := sector_scale cut h hm hb (s:=1/2) (by norm_num) (by norm_num)
  rw [show (1/2:ℝ)*m = m/2 by ring,
    show (1 + 4*((1/2:ℝ)/(1-1/2))) = 5 by norm_num] at ht
  exact ht

end
end Paper.Occupied

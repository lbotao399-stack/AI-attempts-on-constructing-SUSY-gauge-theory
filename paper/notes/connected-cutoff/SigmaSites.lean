import SigmaGrowth
import AxialSelection

/-! # All orders of the signed microscopic pairs

The ordered products use the same auxiliary Grassmann field, even for
coincident sites. The only normalization is by the full vacuum on the
same gauge measure. No division takes place at a fixed gauge field.
-/
namespace Paper.Occupied
open MeasureTheory ConnectedCutoff
noncomputable section

private theorem ordered_sum_pow {ι R : Type*} [Fintype ι] [Semiring R]
    (F : ι → R) (j : ℕ) :
    (∑ p, F p)^j = ∑ v : Fin j → ι, (List.ofFn fun i => F (v i)).prod := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',ih,Finset.sum_mul]
    rw [← (Fin.consEquiv (fun _ : Fin (j+1) => ι)).sum_comp,Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [List.ofFn_succ,Fin.consEquiv]

variable {N : ℕ+}

/-- A complete chiral pair summed over the three adjoint colours. -/
def signedPair (p : Lattice N × Bool) : Grassmann N :=
  if p.2 then ∑ a : Fin 3, gluino (p.1,0,a) * gluino (p.1,1,a)
  else -(∑ a : Fin 3, gluino (p.1,2,a) * gluino (p.1,3,a))

theorem signedPair_eq (x : Lattice N) (u : Bool) :
    signedPair (x,u) = (1/2:ℂ) • plainBilinear x u := by
  have e (s t : Fin 4) :
      (chargeConj * ((1/2:ℂ) • (1 + (if u then 1 else -1 : ℂ) • gammaFive))) s t =
      !![0,(if u then 1 else 0 : ℂ),0,0; (if u then -1 else 0 : ℂ),0,0,0;
        0,0,0,(if u then 0 else -1 : ℂ); 0,0,(if u then 0 else 1 : ℂ),0] s t := by
    fin_cases s <;> fin_cases t <;> cases u <;>
      simp [chargeConj,gammaFive,Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
      norm_num
  have sw (s t : Fin 4) (a : Fin 3) :
      gluino (x,s,a) * gluino (x,t,a) = -(gluino (x,t,a) * gluino (x,s,a)) :=
    gen_swap (x,s,a) (x,t,a)
  unfold plainBilinear
  simp only [e]
  cases u <;>
    simp [signedPair,Fin.sum_univ_four,sw 1 0,sw 3 2] <;> module

theorem signedPair_sum :
    form (onSpin (N:=N) chargeConj) = ∑ p : Lattice N × Bool, signedPair p := by
  rw [axial_charge_form,Fintype.sum_prod_type,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [signedPair_eq,smul_add,add_comm]

/-- The sum runs over functions, including all repetitions. -/
theorem signedPair_pow (j : ℕ) :
    form (onSpin (N:=N) chargeConj)^j =
      ∑ v : Fin j → Lattice N × Bool, (List.ofFn fun i => signedPair (v i)).prod := by
  rw [signedPair_sum,ordered_sum_pow]

variable (cut : Lattice N) {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U))

def sigmaSiteMoment (μ : Measure (GaugeField (N*2))) {j : ℕ}
    (v : Fin j → Lattice N × Bool) : ℂ :=
  (∫ U, fiber cut (fermionLinks U) (List.ofFn fun i => signedPair (v i)).prod ∂μ) /
    ∫ U, fiber cut (fermionLinks U) 1 ∂μ

include h

theorem sigma_fiber_integrable (A : Grassmann N) :
    Integrable (fun U => fiber cut (fermionLinks U) A) μ := by
  have g := tame_gaussian (masked_entry (form_continuous cut))
  obtain ⟨a,C,b⟩ := (g.mul (tame_const (rawAverage A))) berezinOn
  refine (Integrable.of_bound a.aestronglyMeasurable C (ae_of_all μ b)).congr ?_
  filter_upwards [h] with U hu
  rw [masked_eq _ hu,fiber_raw]
  rfl

theorem sigmaMoment_sites (j : ℕ) :
    sigmaMoment cut μ j = ∑ v : Fin j → Lattice N × Bool, sigmaSiteMoment cut μ v := by
  simp only [sigmaMoment,signedPair_pow,map_sum,sigmaSiteMoment]
  rw [integral_finsetSum _ (fun _ _ => sigma_fiber_integrable cut h _),Finset.sum_div]

theorem sigmaMoment_of_sites {j : ℕ} {B : ℝ}
    (hb : ∀ v : Fin j → Lattice N × Bool, ‖sigmaSiteMoment cut μ v‖ ≤ B) :
    ‖sigmaMoment cut μ j‖ ≤ (2*(N.val:ℝ)^4)^j * B := by
  rw [sigmaMoment_sites cut h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun v _ => hb v)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simp only [Lattice,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_bool,ZMod.card,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  rw [mul_comm _ (2:ℝ)]

/-- A site estimate with the factor j^j pays for all ordered labels.
The factorial converts the resulting moment to the mass coefficient. -/
theorem sigmaMoment_site_growth {j : ℕ} {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hb : ∀ v : Fin j → Lattice N × Bool,
      ‖sigmaSiteMoment cut μ v‖ ≤ K * (A * (j:ℝ))^j) :
    ‖sigmaMoment cut μ j‖ ≤
      j.factorial * (K * (2*(N.val:ℝ)^4 * A * Real.exp 1)^j) := by
  have hs : (j:ℝ)^j ≤ Real.exp 1^j * j.factorial := by
    rw [← Real.exp_nat_mul,mul_one]
    exact (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j : (0:ℝ) < j.factorial)).mp
      (Real.pow_div_factorial_le_exp j (by positivity) j)
  refine (sigmaMoment_of_sites cut h hb).trans ?_
  rw [mul_pow A]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (pow_nonneg ha j)) hk)
    (by positivity))
  rw [mul_pow (_ * A),mul_pow _ A]
  apply le_of_eq
  ring

variable (h0 : 0 < massPartition cut μ 0)
include h0

theorem massCoeff_of_sites {j : ℕ} (hj : j ≤ 6 * N.val^4)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hb : ∀ v : Fin j → Lattice N × Bool,
      ‖sigmaSiteMoment cut μ v‖ ≤ K * (A * (j:ℝ))^j) :
    massCoeff cut μ j ≤ K * (2*(N.val:ℝ)^4 * A * Real.exp 1)^j * massPartition cut μ 0 :=
  (sigmaMoment_bound_iff cut h h0 j hj _).mp (sigmaMoment_site_growth cut h hk ha hb)

/-- The two site constants are allowed to grow with the side.
At positive orders the terminal factor can be charged once to each list. -/
theorem mass_ratio_site_growth (hn : 2 ≤ N.val)
    {K A : ℝ} (hk : 0 ≤ K) (ha : 0 ≤ A) {d b : ℕ}
    (hkN : K ≤ (N.val:ℝ)^d) (haN : 2 * A * Real.exp 1 ≤ (N.val:ℝ)^b)
    (hb : ∀ j : ℕ, 0 < j → j ≤ 6 * N.val^4 → ∀ v : Fin j → Lattice N × Bool,
      ‖sigmaSiteMoment cut μ v‖ ≤ K * (A * (j:ℝ))^j) :
    massPartition cut μ (((N.val:ℝ)^(d+(4+b)+1))⁻¹) / massPartition cut μ 0 ≤ 2 := by
  have hv : 1 ≤ (N.val:ℝ) := by exact_mod_cast N.pos
  have he : 2*(N.val:ℝ)^4 * A * Real.exp 1 ≤ (N.val:ℝ)^(4+b) := by
    rw [pow_add]
    apply le_trans _ (mul_le_mul_of_nonneg_left haN (pow_nonneg (by positivity) 4))
    apply le_of_eq
    ac_rfl
  have hl : ∀ j ≤ 6*N.val^4,
      massCoeff cut μ j ≤ 1 * (N.val:ℝ)^(0+(d+(4+b))*j) * massPartition cut μ 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hp
    · simp [mass_partition_zero cut h]
    refine (massCoeff_of_sites cut h h0 hj hk ha (hb j hp hj)).trans ?_
    rw [one_mul,zero_add,add_mul,pow_add,pow_mul _ (4+b)]
    apply mul_le_mul_of_nonneg_right _ h0.le
    exact mul_le_mul (hkN.trans (pow_le_pow_right₀ hv (Nat.le_mul_of_pos_right _ hp)))
      (pow_le_pow_left₀ (by positivity) he j) (by positivity) (by positivity)
  simpa using mass_ratio_of_coeff cut h h0 (b:=d+(4+b)) (d:=0) (C:=1) zero_le_one hn hl

end
end Paper.Occupied

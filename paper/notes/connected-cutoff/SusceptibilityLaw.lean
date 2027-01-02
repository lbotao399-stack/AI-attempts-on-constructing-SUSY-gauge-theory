import Susceptibility
import OddComparison
import SharpSites

/-! # The common contact term for the actual sharp and smooth regulators -/
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
namespace Paper.Occupied
open ConnectedCutoff Reflection MeasureTheory
noncomputable section
variable {N : ℕ+}

/-- Zero momentum, with all coincident contacts and the original subtraction.
This sum is over the entire lattice, including equal times. -/
def susceptibility (cut : Lattice N) (μ : Measure (GaugeField (N*2))) :=
  baseMoment cut μ (fun U => ((1/2:ℂ) • ∑ x : Lattice N,
    (latticeField x U (.bilinear true) + latticeField x U (.bilinear false)))^2) /
    baseMoment cut μ (fun _ => 1)

theorem susceptibility_mass (cut : Lattice N)
    {μ : Measure (GaugeField (N*2))} [IsFiniteMeasure μ]
    (h : ∀ᵐ U ∂μ, Regular (fermionLinks U) ∧ ∃ k : ℤ, latticeIndex cut (fermionLinks U) = 4*k)
    (h0 : 0 < massPartition cut μ 0) :
    susceptibility cut μ =
      Complex.ofReal (2 * (massCoeff cut μ 2 / massPartition cut μ 0)) - ((6*N.val^4:ℕ):ℂ) := by
  have h2 : 0 < N.val^4 := pow_pos N.pos 4
  rw [susceptibility,susceptibility_normalized cut h h0,
    sigmaMoment_eq cut (h.mono fun _ hu => hu.1) 2 (by omega),Nat.factorial_two,
    Nat.cast_ofNat,mul_div_assoc]

theorem susceptibility_regulators :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ (δ : ℝ) (c : SU2 → ℝ) (hc : IsCutoff c), 0 < δ ∧
      ∀ (M : ℕ+) (clip : YM.RG.Clip) (β b t : ℝ), 0 < t → t ≤ δ →
        let cut := opposite (M*2*B)
        let μ := weightLaw (wilsonFamily (M*2*B) β hc)
        let ν := sharpLaw (M*2*B) clip b t
        susceptibility cut μ - susceptibility cut ν =
          Complex.ofReal (2 * (massCoeff cut μ 2 / massPartition cut μ 0 -
                               massCoeff cut ν 2 / massPartition cut ν 0)) := by
  obtain ⟨B₀,H⟩ := supported_index_four
  refine ⟨B₀,fun B hB => ?_⟩
  obtain ⟨ε,he,h⟩ := H B hB
  let δ := min ε (1/2000)
  have hd : 0 < δ := lt_min he (by norm_num)
  have h1 : δ ≤ 1/2000 := min_le_right _ _
  have hs : δ ≤ ε := min_le_left _ _
  obtain ⟨hc,hc',_⟩ := unitBump_cutoff hd (h1.trans (by norm_num))
  refine ⟨δ,unitBump δ,hc,hd,fun M clip β b t ht ht' => ?_⟩
  intro cut μ ν
  have hL : ∀ᵐ U ∂μ, Regular (fermionLinks U) ∧ ∃ k : ℤ,
      latticeIndex cut (fermionLinks U) = 4*k := by
    unfold μ
    rw [weightLaw,ae_withDensity_iff (wilsonFamily _ β hc).continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun U hu => h M β (unitBump δ)
      (fun g hg => (hc' g hg).trans ((half_le_self hd.le).trans hs)) U ?_
    exact fun hz => hu (by
      change ENNReal.ofReal (wilsonWeight β (unitBump δ) U) = 0
      rw [hz,ENNReal.ofReal_zero])
  have hR : ∀ᵐ U ∂ν, Regular (fermionLinks U) ∧ ∃ k : ℤ,
      latticeIndex cut (fermionLinks U) = 4*k := by
    unfold ν
    rw [sharpLaw,ae_withDensity_iff' (sharp_weight_integrable _ clip b t).aemeasurable.ennreal_ofReal]
    refine ae_of_all _ fun U hu => h M 0 (actionCutoff t b (flowAction clip)) ?_ U ?_
    · intro g hg
      exact (show size g ≤ t from le_of_not_gt fun hgt =>
        hg (if_neg (not_le_of_gt hgt))).trans (ht'.trans hs)
    · exact fun hz => hu (by rw [hz,ENNReal.ofReal_zero])
  rw [susceptibility_mass cut hL (weightLaw_vacuum _ _),
    susceptibility_mass cut hR (sharpLaw_vacuum _ clip b t ht (ht'.trans h1)),
    sub_sub_sub_cancel_right,mul_sub,Complex.ofReal_sub]

end
end Paper.Occupied

import ChiralTransfer
import SignedReading
import YM.CF.Vale.Inca
import YM.CF.Thera.Jolt
import YM.Work.E09.Scales

/-! # Divisibility on the actual mesh and both cutoff laws

The fixed divisor in the index theorem can be taken from a power of the
mesh ratio. Neither the period nor the original block has to be enlarged.
The temperature is written as in Month.boot, with the prescribed
coupling and slope expanded. No condition on the moving bare couplings
is needed.
-/
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice MeasureTheory Filter ConnectedCutoff Reflection
open scoped Matrix.Norms.L2Operator Topology ComplexOrder
noncomputable section
variable {N : Side}

theorem mesh_index_radius (L : Side) (hL : 1 < L.val) :
    ∃ ε > (0 : ℝ), ε ≤ 1/2000 ∧ ∀ᶠ k : ℕ in atTop, ∀ (m B : Side)
      (cut : Site (cell m B L k)) (U : GaugeField (cell m B L k * 2)),
      U ∈ collar (cell m B L k) ε →
      Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j := by
  obtain ⟨b,hb⟩ := index_multiple
  have he : b ≤ (L^b).val := by
    rw [PNat.pow_coe]
    exact (Nat.lt_pow_self hL).le
  obtain ⟨e,he',h⟩ := hb _ he
  refine ⟨min e (1/2000),lt_min he' (by norm_num),min_le_right _ _,?_⟩
  have hh (n : Side) (hn : ∃ M : Side, n = M*2*(L^b)) (cut : Site n)
      (U : GaugeField (n*2)) (hu : U ∈ collar n (min e (1/2000))) :
      Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j := by
    obtain ⟨M,rfl⟩ := hn
    apply h M cut U
    intro x i j hij
    rcases lt_or_gt_of_ne hij with hi|hi
    · exact (hu (x,i,j) hi).trans (min_le_left _ _)
    · rw [plaquette_flip]
      exact (size_inv _).le.trans ((hu (x,j,i) hi).trans (min_le_left _ _))
  filter_upwards [eventually_ge_atTop b] with k hk m B
  apply hh
  refine ⟨m * L^(k-b) * B, ?_⟩
  change m * L^k * 2 * B = _
  rw [show L^k = L^(k-b)*L^b by rw [← pow_add,Nat.sub_add_cancel hk]]
  ac_rfl

theorem mesh_threshold_small (L : Side) (hL : 1 < L.val) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ x : ℝ, 0 ≤ x →
      0 < Pressure.temp (x+k*(SU.group.slopeConstant * Real.log L.val)) ∧
        Pressure.temp (x+k*(SU.group.slopeConstant * Real.log L.val)) ≤ ε := by
  have ht : Tendsto Pressure.temp atTop (𝓝 0) := by
    simpa using Work.E09.radiusB_temp 0
  obtain ⟨u,hu⟩ := eventually_atTop.mp ((ht.eventually (ge_mem_nhds he)).and
    (eventually_gt_atTop (0:ℝ)))
  have hs : 0 < SU.group.slopeConstant * Real.log L.val :=
    mul_pos (Gauge.slopeConstant_pos Thera.yet_one) (Real.log_pos (by exact_mod_cast hL))
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually
    (eventually_ge_atTop u)] with k hk x hx
  have h := hu _ (hk.trans (le_add_of_nonneg_left hx))
  exact ⟨Work.E09.temp_pos h.2,h.1⟩

/-- A single threshold for the smooth cutoff and all the sharp starts, uniformly
in the period, block, reference coupling, bare couplings and seam. -/
theorem mesh_index_laws (L : Side) (hL : 1 < L.val) :
    ∃ ε > (0 : ℝ), ε ≤ 1/2000 ∧ ∀ᶠ k : ℕ in atTop, ∀ (m B : Side)
      (cut : Site (cell m B L k)),
      (∀ (x β : ℝ), 0 ≤ x → ∀ clip : RG.Clip,
        ∀ᵐ U ∂sharpLaw (cell m B L k) clip β
          (Pressure.temp (x+k*(SU.group.slopeConstant * Real.log L.val))),
          Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j) ∧
      (∀ (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w), (∀ g, w g ≠ 0 → size g ≤ ε) →
        ∀ᵐ U ∂weightLaw (wilsonFamily (cell m B L k) β hw),
          Regular (fermionLinks U) ∧ ∃ j : ℤ, latticeIndex cut (fermionLinks U) = 4*j) := by
  obtain ⟨ε,he,he',h⟩ := mesh_index_radius L hL
  refine ⟨ε,he,he',?_⟩
  filter_upwards [h,mesh_threshold_small L hL he] with k hk ht m B cut
  constructor
  · intro x β hx clip
    rw [sharpLaw,ae_withDensity_iff' (sharp_weight_integrable _ _ _ _).aemeasurable.ennreal_ofReal]
    refine ae_of_all _ fun U hu => hk m B cut U ?_
    have hmask : U ∈ collar _ (Pressure.temp (x+k*(SU.group.slopeConstant * Real.log L.val))) := by
      by_contra hn
      exact hu (by rw [bare_weight,if_neg (mt (faceMask_iff U _).mp hn),ENNReal.ofReal_zero])
    exact fun p hp => (hmask p hp).trans (ht x hx).2
  · intro β w hw hs
    rw [weightLaw,ae_withDensity_iff (wilsonFamily _ β hw).continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun U hu => hk m B cut U ?_
    have hd : wilsonWeight β w U ≠ 0 := fun h => hu (by
      change ENNReal.ofReal (wilsonWeight β w U) = 0
      rw [h,ENNReal.ofReal_zero])
    intro p hp
    have hn := (Finset.prod_ne_zero_iff.mp hd) p (Finset.mem_univ _)
    rw [if_pos hp] at hn
    exact hs _ (right_ne_zero_of_mul hn)

end
end Paper.Occupied

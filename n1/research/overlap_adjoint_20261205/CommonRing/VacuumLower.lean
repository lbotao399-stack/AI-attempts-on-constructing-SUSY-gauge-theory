import XuGap.NativePairActualVacuumSource947

/-! Retain the quantitative patch bound in the denominator. -/
noncomputable section
open MeasureTheory Filter Topology Set
open XuGap.NativePairMarginalIntegral947 XuGap.NativePairActualVacuumSource947
open scoped ENNReal BigOperators
namespace XuGap.NativeSchwartz

variable {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X] [MeasurableSpace Ω]

theorem vacuum_patch_floor
    {μ:Measure X} [IsProbabilityMeasure μ] [Measure.IsOpenPosMeasure μ]
    {Aflat:Set X} (hA:MeasurableSet Aflat) (ho:IsOpen Aflat) (hne:Aflat.Nonempty)
    {n:ℕ} [NeZero n] {C x c Zcomp:ℝ} (hc:0<c)
    (V:ActualPairVacuumSource (Ω:=Ω) μ Aflat n C x c Zcomp):
    0 < vacuumFloor C x c n * μ.real Aflat ∧
      vacuumFloor C x c n * μ.real Aflat ≤ Zcomp := by
  letI:IsFiniteMeasure V.raw:=V.hfinite
  have hI:Integrable V.K μ:=Measure.integrable_toReal_rnDeriv.congr V.hDensity.symm
  have hNon:∀ᵐ U ∂μ,0≤V.K U:=by
    filter_upwards [V.hDensity] with U hU
    rw [hU];exact ENNReal.toReal_nonneg
  have hZ:∫ U,V.K U ∂μ=Zcomp:=by
    calc
      _=∫ U,((V.raw.map V.terminal).rnDeriv μ U).toReal ∂μ:=integral_congr_ae V.hDensity
      _=(V.raw.map V.terminal).real Set.univ:=Measure.integral_toReal_rnDeriv V.hAC
      _=V.raw.real Set.univ:=by
        rw [measureReal_def,measureReal_def,Measure.map_apply V.hterminal MeasurableSet.univ,preimage_univ]
      _=Zcomp:=V.hRawMass.symm
  have hLow:=compensated_roster_patch (I:=Fin 1) μ Aflat hA (fun _=>V.K)
      (vacuumFloor C x c n) (vacuumFloor_pos C x c n hc) (fun _=>hI)
      (by filter_upwards [hNon] with U hU i; exact hU)
      (by intro U hU
          simpa only [Fin.sum_univ_one] using vacuumFlat_point_floor C x c n hc
            (V.G U) (V.Aocc U) (V.R U) (V.K U)
              (V.hG U hU) (V.hA U hU) (V.hRel U hU) (V.hK U hU))
  have hLow':vacuumFloor C x c n*μ.real Aflat≤Zcomp:=by
    simpa only [Fin.sum_univ_one,hZ] using hLow
  have hPos:0<μ.real Aflat:=ENNReal.toReal_pos (ho.measure_ne_zero μ hne) (measure_ne_top μ Aflat)
  exact ⟨mul_pos (vacuumFloor_pos C x c n hc) hPos,hLow'⟩

theorem compensated_sum_bound {I : Type*} [Fintype I]
    (Z u : ℝ) (N : I → ℝ) (C b : ℝ) (hb : 0 < b)
    (hZp : 0 < Real.exp (-u)*Z) (hZ : Real.exp (-u)*Z ≤ C)
    (hN : b ≤ ∑ i, Real.exp (-u)*N i) :
    b/C ≤ ∑ i, N i/Z := by
  have pos : 0 < Z := pos_of_mul_pos_right hZp (Real.exp_pos _).le
  rw [← Finset.mul_sum] at hN
  rw [← Finset.sum_div]
  calc
    b / C ≤ b / (Real.exp (-u)*Z) := div_le_div_of_nonneg_left hb.le hZp hZ
    _ ≤ (Real.exp (-u)*(∑ i, N i)) / (Real.exp (-u)*Z) := div_le_div_of_nonneg_right hN hZp.le
    _ = _ := mul_div_mul_left _ _ (Real.exp_pos _).ne'

#print axioms XuGap.NativeSchwartz.vacuum_patch_floor
#print axioms XuGap.NativeSchwartz.compensated_sum_bound
end XuGap.NativeSchwartz

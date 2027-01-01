import Su2Construction.ThermalStatement
import Su2Thermal.Proof

/-! The comparison is an identity of all normalized exterior polynomials,
including arbitrary event restrictions and singular finite masses. -/
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
set_option maxHeartbeats 300000
set_option maxRecDepth 4200

namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied
attribute [local instance] slot_nonzero

variable (r : XuGap.ActualFiniteSU2OverlapU01.FixedRegulator)

theorem square_shift (U : r.gaugeConfig) (j : Fin 4) :
    shift (n:=(square r).geometry.n) U j = XuGap.ActualFiniteSU2OverlapU01.shift U j := by
  fin_cases j <;> rfl

theorem square_kernel (U : r.gaugeConfig) (m : ℝ) :
    majoranaMatrix (n:=(square r).geometry.n) U m =
      XuGap.ActualFiniteSU2OverlapU01.majoranaMatrix U m := by
  simp only [majoranaMatrix,massive,overlap,wilsonH,wilsonX,wilsonLap,wilsonDiff,square_shift r U]
  rfl

theorem square_vacuum (U : r.gaugeConfig) (m : ℝ) :
    vacuum (n:=(square r).geometry.n) U m = XuGap.ActualFiniteSU2OverlapU01.vacuum U m := by
  unfold vacuum
  rw [square_kernel]
  rfl

theorem square_partition (m : ℝ) : denominator (n:=(square r).geometry.n) r.beta m =
    XuGap.ActualFiniteSU2OverlapU01.denominator (n:=r.geometry.n) r.beta m := by
  simp only [denominator,square_vacuum r]
  rfl

theorem square_field (U : r.gaugeConfig) (m : ℝ) :
    fieldKet (n:=(square r).geometry.n) U m = XuGap.OriginalMeasure.Occupied.fieldKet U m := by
  unfold fieldKet
  rw [square_kernel r U m]
  rfl

theorem square_density (m : ℝ) (P : XuGap.Su2Construction.SourcePolynomial r) (U : r.gaugeConfig) :
    testDensity (square r) m P U = XuGap.Su2Construction.testDensity r m P U := by
  unfold testDensity
  rw [square_field r U m]
  rfl

theorem square_integral (m : ℝ) (P : XuGap.Su2Construction.SourcePolynomial r) (S : Set r.gaugeConfig) :
    testIntegral (square r) m P S = XuGap.Su2Construction.testIntegral r m P S := by
  have h : denominator (n:=(square r).geometry.n) (square r).beta m =
      XuGap.ActualFiniteSU2OverlapU01.denominator (n:=r.geometry.n) r.beta m := square_partition r m
  unfold testIntegral
  rw [h]
  simp only [square_density r m P]
  rfl

theorem proveSquareLaw : SquareLaw r where
  haar := rfl
  cutoff _ := rfl
  hopping := square_shift r
  kernel := square_kernel r
  oriented := square_vacuum r
  partition := square_partition r
  integral := square_integral r

theorem proveThermalLaw (s : FixedRegulator) : ThermalLaw s where
  slack_norm := ActualU1AdmittedPolarityU01.actual_slack_admitted s.beta
  tail := overlap_tail s.beta
  vacuum_sign U := vacuum_positive s.beta U s.geometry.even
  partition m hm := ⟨massZ_pos s m hm,massZ_cast s m⟩
  tests := proveTestLaw s
  time := proveTimeLaw s
  chart := proveChartLaw s
  smear := proveSmearLaw s
  dress := proveDressLaw s

theorem proveThermalApproximation : ThermalApproximation := by
  intro d C μ hp ht ε hε
  obtain ⟨p₀,hp₀⟩ := proveRadiusLaw.polynomials d C hp ht ε hε
  refine ⟨p₀,?_⟩
  intro p h pB P hP Y a
  have hy : boxTest a Y := proveBoxLaw.source hP p
  refine ⟨hy,?_,?_⟩
  · intro s m hm
    exact hp₀ p h s m hm (P s)
  · intro s u hs hu U V ha k t Q hQ
    exact proveBoxLaw.pair_bridge (proveBoxLaw.words (fun _ => Y) t (fun _ => hy))
      hQ s u hs hu U V ha

end Thermal.Su2Construction

namespace XuGap.Su2Construction

theorem thermal_construction : ThermalConstruction := by
  refine ⟨spatial_construction,Thermal.Su2Construction.proveBoxLaw,
    Thermal.Su2Construction.proveRadiusLaw,Thermal.Su2Construction.proveThermalLaw,
    Thermal.Su2Construction.proveThermalApproximation,Thermal.Su2Construction.proveSquareLaw,?_⟩
  intro s q
  obtain ⟨_,_,_,_,_,_,_,hq,_⟩ := spatial_construction.2.2.2.2 s
  exact (Thermal.Su2Construction.square_integral s.reference s.mass
    (insertion s.reference (fun _ => 1) q.rows) Set.univ).trans (hq q)

#print axioms thermal_construction

end XuGap.Su2Construction
end

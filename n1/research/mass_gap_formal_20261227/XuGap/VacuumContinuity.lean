import XuGap.VacuumSpin

/-!
# Continuity of the four real coordinates from the Weyl lift
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem momentumPair_recover (k : Momentum) :
    let q := fun i j => momentumPair k (spinUnit i) (spinUnit j)
    k 0 = ((q 0 0).re + (q 1 1).re)/2 ∧ k 1 = (q 1 0).re ∧
    k 2 = (q 1 0).im ∧ k 3 = ((q 0 0).re - (q 1 1).re)/2 := by
  simp [momentumPair_apply,spinSymbol,spinUnit,Pi.single_apply]

variable {a} (b : AxialSpin a) [IsTopologicalGroup L]

include b in
theorem AxialSpin.motion_cont (k : Momentum) :
    Continuous fun g => X.action.four g k := by
  let q := fun i j g => momentumPair (X.action.four g k) (spinUnit i) (spinUnit j)
  have h (i j : Fin 2) : Continuous (q i j) := by
    let v := (spinUnit i,spinUnit j)
    refine ((weyl_pair_continuous (momentumPair k)).comp
      ((b.cont_row v).comp continuous_inv)).congr ?_
    intro g
    exact (b.inverse_pair g k v).symm
  let p := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
  suffices hc : Continuous (fun g => p (X.action.four g k)) from p.symm.continuous.comp hc
  apply continuous_pi
  intro i
  fin_cases i
  · exact (((Complex.continuous_re.comp (h 0 0)).add
      (Complex.continuous_re.comp (h 1 1))).div_const 2).congr
      (fun g => (momentumPair_recover (X.action.four g k)).1.symm)
  · exact (Complex.continuous_re.comp (h 1 0)).congr
      (fun g => (momentumPair_recover (X.action.four g k)).2.1.symm)
  · exact (Complex.continuous_im.comp (h 1 0)).congr
      (fun g => (momentumPair_recover (X.action.four g k)).2.2.1.symm)
  exact (((Complex.continuous_re.comp (h 0 0)).sub
    (Complex.continuous_re.comp (h 1 1))).div_const 2).congr
    (fun g => (momentumPair_recover (X.action.four g k)).2.2.2.symm)

variable [MeasurableSpace L] [BorelSpace L]

include b in
theorem AxialSpin.motion_measurable :
    Measurable fun x : L × Momentum => X.action.four x.1 x.2 := by
  have h := measurable_uncurry_of_continuous_of_measurable
    (u := fun k : Momentum => fun g : L => X.action.four g k)
    (fun g => jointVector.continuous.comp
      ((X.action.motion g).continuous.comp splitPosition_continuous))
    (fun k => (b.motion_cont k).measurable)
  exact h.comp measurable_swap

#print axioms XuGap.momentumPair_recover
#print axioms XuGap.AxialSpin.motion_cont
#print axioms XuGap.AxialSpin.motion_measurable

end XuGap

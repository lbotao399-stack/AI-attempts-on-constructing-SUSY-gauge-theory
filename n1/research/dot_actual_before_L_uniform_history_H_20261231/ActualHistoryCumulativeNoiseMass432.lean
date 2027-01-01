import ActualHistoryCumulativeNoiseRoster432

/-! Numerical geometric price of the actual distinct propagated
noise endpoints. No depth-dependent multiplication or count. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo

def actualHistNoiseMass432 (ns:List ActualHistNoiseEndpoint432):ℝ:=
  (ns.map (fun n=>1/(n.1.width:ℝ)^2)).sum

theorem actualHistNoiseMassNonnegative432 (ns:List ActualHistNoiseEndpoint432):
    0≤actualHistNoiseMass432 ns:=by
  induction ns with
  | nil=>simp [actualHistNoiseMass432]
  | cons n ns ih=>
    simp only [actualHistNoiseMass432,List.map_cons,List.sum_cons] at *
    positivity

theorem actualHistNoiseMassPropagate432 (s:ActualOrdinaryHistoryStep)
    (ns:List ActualHistNoiseEndpoint432):
    actualHistNoiseMass432 (actualHistNoisePropagate432 s ns)=
      actualHistNoiseMass432 ns/(s.L:ℝ)^2:=by
  induction ns with
  | nil=>simp [actualHistNoiseMass432,actualHistNoisePropagate432]
  | cons n ns ih=>
    have htail:=ih
    change 1/((s.L*n.1.width:ℕ):ℝ)^2+
      actualHistNoiseMass432 (actualHistNoisePropagate432 s ns)=_
    rw [htail]
    simp only [actualHistNoiseMass432,List.map_cons,List.sum_cons,Nat.cast_mul,
      mul_pow,div_mul_eq_div_div_swap]
    ring

theorem actualHistNoiseMassAppend432 (C:ActualHistCumulativeCovState432)
    (s:ActualOrdinaryHistoryStep):
    actualHistNoiseMass432 (actualHistCovStateAppend432 C s).noise=
      actualHistNoiseMass432 C.noise/(s.L:ℝ)^2+1:=by
  unfold actualHistCovStateAppend432
  simp only [actualHistNoiseMass432,List.map_append,List.sum_append,List.map_singleton,
    List.sum_cons,List.sum_nil,add_zero,actualHistEmptyCumulative432,Nat.cast_one,one_pow,div_one]
  exact congrArg (fun x:ℝ=>x+1) (actualHistNoiseMassPropagate432 s C.noise)

theorem actualHistNoiseMassAppendCap432 (C:ActualHistCumulativeCovState432)
    (s:ActualOrdinaryHistoryStep)(hL:3≤s.L)(hC:actualHistNoiseMass432 C.noise≤2):
    actualHistNoiseMass432 (actualHistCovStateAppend432 C s).noise≤2:=by
  rw [actualHistNoiseMassAppend432]
  have hpos:0<(s.L:ℝ)^2:=by positivity
  have hsq:9≤(s.L:ℝ)^2:=by
    have h:(3:ℝ)≤s.L:=by exact_mod_cast hL
    nlinarith
  have hq:actualHistNoiseMass432 C.noise/(s.L:ℝ)^2≤1:=
    (div_le_iff₀ hpos).mpr (by linarith)
  linarith

theorem actualHistNoiseMassFoldCap432
    (steps:List ActualOrdinaryHistoryStep)(C:ActualHistCumulativeCovState432)
    (hC:actualHistNoiseMass432 C.noise≤2)(hL:∀s∈steps,3≤s.L):
    actualHistNoiseMass432 (steps.foldl actualHistCovStateAppend432 C).noise≤2:=by
  induction steps generalizing C with
  | nil=>exact hC
  | cons s steps ih=>
    exact ih _ (actualHistNoiseMassAppendCap432 C s (hL s (by simp)) hC)
      (fun t ht=>hL t (by simp [ht]))

theorem actualDiagonalHistoryNoiseMassCap432
    (steps:List ActualOrdinaryHistoryStep)(hL:∀s∈steps,3≤s.L):
    actualHistNoiseMass432
      (steps.foldl actualHistCovStateAppend432 actualHistCovStateEmpty432).noise≤2:=by
  apply actualHistNoiseMassFoldCap432 steps
  · norm_num [actualHistNoiseMass432,actualHistCovStateEmpty432]
  · exact hL

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDiagonalHistoryNoiseMassCap432

import ActualBufferedHeatTermPrefix432
import ActualBufferedCabinCueScalar432
/-! The actual original terminal packed heat donor has the same
cue-independent SU(2) seed and exact original cue law net0.
Integrate ONLY the true scalar cabin against that law; it is
not set equal to 1. The actual primal and Guard are retained. -/
namespace Paper
open YM YM.CF YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Phase YM.CF.Buffered YM.CF.RP YM.CF.Scroll YM.CF.Brace YM.Lattice YM.RG MeasureTheory Matrix
open scoped Classical Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
set_option maxHeartbeats 1000000
variable {m B:Side}{c:Phase.Part m B}
def actualBufferedHeatRawRead432(l:Foot m B)(u:ℝ)(U:Skin m B)
    (v:Site (CSide m B)→Vect)(A:Glass m B):ℂ:=
  inner ℂ (linearB (CSide m B))
    (acts (A*quant (n:=Xmind m B) (grow (wiel m B l U) u))
      (pairWave (n:=Xmind m B) (Cfield v)))
theorem actualBufferedHeatCuePoint432(p:Pinning m B)(W:Scroll m B c)(clip:Clip)
    (β t e u:ℝ)(l:Foot m B)(F:Skin m B→Glass m B)
    (v:Site (CSide m B)→Vect)(U:Skin m B)(x:Cue m):
    heatTerm p W clip β t e u l (fun z=>F z.1) (U,x)=
      if Guard U e then
        (Nova.primal clip (Domain m B) β t U:ℂ)*
          actualBufferedHeatRawRead432 l u U v (F U)*
          ((Phase.law m B U x:ℂ)*Complex.exp (-p.cabin W (U,x)))
      else 0:=by
  unfold heatTerm actualBufferedHeatRawRead432
  by_cases hG:Guard U e
  · rw [if_pos hG]
    by_cases hL:Phase.law m B U x=0
    · have hn:(U,x)∉TallyR m B e 0:=by
        rw [actualBufferedHeatTallyZero432];simp [hL]
      rw [Set.indicator_of_notMem hn]
      simp [hL]
    · have hm:(U,x)∈TallyR m B e 0:=(actualBufferedHeatTallyZero432 _ _ _ _).mpr ⟨hG,hL⟩
      rw [Set.indicator_of_mem hm,actualBufferedHeatNetZero432,actualPortBufferedHeatPairConst432 _ _ _ _ _]
      simp only [one_mul,neg_mul]
      ring
  · rw [if_neg hG]
    have hn:(U,x)∉TallyR m B e 0:=by
      rw [actualBufferedHeatTallyZero432];simp [hG]
    rw [Set.indicator_of_notMem hn,mul_zero]
theorem actualBufferedHeatCueReduction432(p:Pinning m B)(W:Scroll m B c)(clip:Clip)
    (β t e u:ℝ)(l:Foot m B)(F:Skin m B→Glass m B)
    (v:Site (CSide m B)→Vect)
    (hI:Integrable (heatTerm p W clip β t e u l (fun z=>F z.1)) (wheel m B)):
    heatNum p W clip β t e u l (fun z=>F z.1)=
      ∫U:Skin m B,(if Guard U e then
        (Nova.primal clip (Domain m B) β t U:ℂ)*
          actualBufferedHeatRawRead432 l u U v (F U)*
          actualBufferedCabinCueScalar432 p W U else 0) ∂barrow m B:=by
  unfold heatNum wheel
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [] with U
  simp_rw [actualBufferedHeatCuePoint432 p W clip β t e u l F v]
  by_cases hG:Guard U e
  · simp only [if_pos hG]
    rw [integral_const_mul]
    rfl
  · simp [hG]
end
end Paper
#print axioms Paper.actualBufferedHeatCuePoint432
#print axioms Paper.actualBufferedHeatCueReduction432

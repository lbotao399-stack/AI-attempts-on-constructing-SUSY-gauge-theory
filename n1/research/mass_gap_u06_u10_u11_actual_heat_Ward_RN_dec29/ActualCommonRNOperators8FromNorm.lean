import XuGap.ActualCommonRNNormWardBand
noncomputable section
open Set Filter Topology Finset
namespace XuGap
variable {H W L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
  {S:JointSpectrum H} (G:ActualRNU18Registry S W L)
  (qLabel barLabel:Fin 2→Bool×W→Bool×W)
  (qParity:∀ i a,G.F.parity (qLabel i a)= !G.F.parity a)
  (barParity:∀ i a,G.F.parity (barLabel i a)= !G.F.parity a)
  (hQ:∀ i a (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ j,
    Tendsto (fun n:ℕ=>(∑ k∈range n,(G.Q i).col k*S.resolution.band k*(G.F.forward a f).cols j)-
      actualRNFieldParityScalar (G.F.parity a)•((G.F.forward a f).cols j*(G.Q i).col j)-(G.F.forward (qLabel i a) f).cols j) atTop (𝓝 0))
  (hB:∀ i a (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→∀ j,
    Tendsto (fun n:ℕ=>(∑ k∈range n,(G.B i).col k*S.resolution.band k*(G.F.forward a f).cols j)-
      actualRNFieldParityScalar (G.F.parity a)•((G.F.forward a f).cols j*(G.B i).col j)-(G.F.forward (barLabel i a) f).cols j) atTop (𝓝 0))

/-- Literal original norm-limit Ward source on the same canonical
physical column registry is sufficient for the selected Operators8
catalogue, not merely a weak vacuum Ward or common-core guess. -/
def actualRNSelectedOperators8FromNorm : ActualOperators8Labels G.sector.fields:=
  actualRNSelectedOperators8 G qLabel barLabel qParity barParity
    (fun i a f hf j v=>actualRNNormWardBand (G.Q i) (G.F.forward a f) (G.F.forward (qLabel i a) f) (G.F.parity a) j (hQ i a f hf j) v)
    (fun i a f hf j v=>actualRNNormWardBand (G.B i) (G.F.forward a f) (G.F.forward (barLabel i a) f) (G.F.parity a) j (hB i a f hf j) v)

#print axioms XuGap.actualRNSelectedOperators8FromNorm
end XuGap

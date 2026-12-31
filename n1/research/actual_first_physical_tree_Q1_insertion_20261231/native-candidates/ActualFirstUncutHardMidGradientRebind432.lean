import ActualFirstStationaryUncutWilsonJet432
import ActualFirstHardMidLinearGradient432

/-! Exact first full uncut stationary source uses the isolated
physical hard gradient/harmonic two-link theorem at its own actual
center translation. No new MID variable or tree substitution. -/
noncomputable section
namespace Step17Source.Occupied.Marked
variable {N:ℕ+}

theorem actualFirstHardMid1_read432 (L:ℕ)(cutF:Paper.Lattice N)
    (A:FirstStationaryPotential (N*2)):
    actualFirstHardMid1_432 L cutF A=
      actualFirstHardMidLinearRead432 (actualCenteredFineShift N L cutF) A:=rfl

theorem actualFirstHardMid1_flat432 (L:ℕ)(cutF:Paper.Lattice N)
    (φ:Paper.Lattice (N*2)→Fin 3→ℝ)(c:Fin 4→Fin 3→ℝ):
    actualFirstHardMid1_432 L cutF (actualPhysicalGradient432 φ+actualPhysicalHarmonic432 c)=
      actualPhysicalGradient432 (actualHardRootPotential432 (actualCenteredFineShift N L cutF) φ)+
      actualPhysicalHarmonic432 (fun μ k=>2*c μ k):=by
  rw [actualFirstHardMid1_read432,actualFirstHardMidLinear_flat432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstHardMid1_read432
#print axioms Step17Source.Occupied.Marked.actualFirstHardMid1_flat432

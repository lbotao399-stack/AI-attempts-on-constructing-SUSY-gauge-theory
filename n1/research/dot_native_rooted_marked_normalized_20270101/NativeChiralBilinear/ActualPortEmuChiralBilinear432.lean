import ActualPortEmuChiralPairSource432
/-! Arbitrary actual chiral spin coefficients can be combined with the
same endpoint invariant color pair. The only required spin support is
no cross-chirality entry; this retains all actual order and R³ scale. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.SU YM.CF.Fock YM.CF.Tulip Matrix Finset
noncomputable section
set_option maxHeartbeats 800000
variable {N:Side}

theorem actualPortEmuChiralBilinear432(J:Op (Single N))(o:Site N)(U:Bkg (More N))(t:E)(R:ℝ)(hR:0≤R)
    (z:Cover)(ord:Lattice.Order)(u:Ket Aux)(K:Op SpinIdx)
    (hK:∀b c,¬((b∉plusHalf)↔(c∉plusHalf))→K b c=0):
    (∑ b,∑ c,K b c •
      (∑ a,∑ d,Pair.fullM u a d •
        (actualPortEmuDressedSigmaLeg432 J o U t R z b a ord*
         actualPortEmuDressedSigmaLeg432 J o U t R z c d ord)))=
     (R:ℂ)^3 • ∑ b,∑ c,K b c •
      (∑ i,∑ j,Pair.fullM u i j •
        (actualPortEmuBareSigmaLeg432 J (o+wrap N z) b i*
         actualPortEmuBareSigmaLeg432 J (o+wrap N z) c j)):=by
  calc
    _=∑ b,∑ c,(R:ℂ)^3 • (K b c •
        (∑ i,∑ j,Pair.fullM u i j •
        (actualPortEmuBareSigmaLeg432 J (o+wrap N z) b i*
         actualPortEmuBareSigmaLeg432 J (o+wrap N z) c j))) :=by
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro c hc
      by_cases h:(b∉plusHalf)↔(c∉plusHalf)
      · rw [actualPortEmuChiralPairSource432 J o U t R hR z b c ord u h]
        exact smul_comm _ _ _
      · simp [hK b c h]
    _=_:=by
      rw [Finset.smul_sum]
      apply sum_congr rfl
      intro b hb
      rw [Finset.smul_sum]

end
end Paper
#print axioms Paper.actualPortEmuChiralBilinear432

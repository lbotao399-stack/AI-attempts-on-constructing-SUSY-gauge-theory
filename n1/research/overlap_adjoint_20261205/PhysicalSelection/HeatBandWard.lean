import PhysicalSelection.ReadThree
import PhysicalSelection.FluxPoint
import CommonRing.BandWard
import XuGap.ActualDiagonalPointSingleBand
import XuGap.OriginalRNPhysicalSelectedChargePacket851
import XuGap.OriginalRNPhysicalBasisContinuum851

/-! First take the bounded matrix identities to the selected carrier.
Only then remove the heat factors on each pair of actual energy bands. -/
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ComplexConjugate CompactlySupported
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 3300000
set_option maxRecDepth 4800
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    (C : ActualRNClosureSpectrum S B v r hMem)

variable {J : JointSpectrum H} (M : OriginalU06HeatFamily851 J)
theorem heat_block_limit (j k : ℕ) (x y : H)
    (hx : J.resolution.band j x = x) (hy : J.resolution.band k y = y) :
    Tendsto (fun n => ⟪x,M.matrix (originalWordHeatTime851 n) y⟫_ℂ)
      atTop (𝓝 ⟪x,(originalU06RNPointRegister851 M).form.block 0 j k y⟫_ℂ) := by
  have e := actualDiagonalPoint_singleBand J.resolution (originalU06RNPointRegister851 M).form
    0 j k x y
  rw [originalU06RNPointRegister_read851] at e
  have l := flux_limit M ⟨J.resolution.band j x,J.resolution.band_smooth j x⟩
    ⟨J.resolution.band k y,J.resolution.band_smooth k y⟩
  rw [e] at l
  simpa only [hx,hy] using l

variable (X Y : OriginalU06HeatFamily851 S)
    (X' Y' : OriginalU06HeatFamily851 C.spectrum)
    (hBand : ∀ j, OriginalRNReadEq851 B C.R (S.resolution.band j) (C.spectrum.resolution.band j))
    (hX : ∀ n, OriginalRNReadEq851 B C.R (X.matrix (originalU06Height851 n))
      (X'.matrix (originalU06Height851 n)))
    (hY : ∀ n, OriginalRNReadEq851 B C.R (Y.matrix (originalU06Height851 n))
      (Y'.matrix (originalU06Height851 n)))
    (Q R : ActualRNDiagonalRegister C.spectrum.resolution)
    (q b : ℕ → H →L[ℂ] H)
    (hq : ∀ j, OriginalRNReadEq851 B C.R (q j) (Q.col j))
    (hb : ∀ j, OriginalRNReadEq851 B C.R (b j) (R.col j))
local notation "D" => C.spectrum.resolution

include hBand hX hY hq hb in
theorem heat_band_ward (p : Bool)
    (ward : ∀ n j k (u w : H),
      ⟪S.resolution.band j u,Y.matrix (originalWordHeatTime851 n) (S.resolution.band k w)⟫_ℂ =
      ⟪b j u,X.matrix (originalWordHeatTime851 n) (S.resolution.band k w)⟫_ℂ -
      actualRNFieldParityScalar p * ⟪S.resolution.band j u,X.matrix (originalWordHeatTime851 n) (q k w)⟫_ℂ) :
    BandWard Q R (originalU06RNPointRegister851 X').form (originalU06RNPointRegister851 Y').form p := by
  intro j k u w
  have hj : (D).band j ((D).band j u) = (D).band j u := by simpa using (D).diagonal j j u
  have hk : (D).band k ((D).band k w) = (D).band k w := by simpa using (D).diagonal k k w
  have hr : (D).band j (R.col j ((D).band j u)) = R.col j ((D).band j u) := by
    rw [← ContinuousLinearMap.mul_apply,R.diagonal,if_pos rfl]
  have ht : (D).band k (Q.col k ((D).band k w)) = Q.col k ((D).band k w) := by
    rw [← ContinuousLinearMap.mul_apply,Q.diagonal,if_pos rfl]
  refine tendsto_nhds_unique_of_eventuallyEq (heat_block_limit Y' j k _ _ hj hk)
    ((heat_block_limit X' j k _ _ hr hk).sub
      ((heat_block_limit X' j k _ _ hj ht).const_mul _)) (Eventually.of_forall fun n => ?_)
  have e := read_three C (actualRNFieldParityScalar p) (hBand j) (hBand k) (hb j) (hq k)
    (hX n) (hY n) (ward n j k) ((D).band j u) ((D).band k w)
  rw [hj,hk] at e
  exact e

#print axioms XuGap.NativeSchwartz.heat_block_limit
#print axioms XuGap.NativeSchwartz.heat_band_ward
end XuGap.NativeSchwartz

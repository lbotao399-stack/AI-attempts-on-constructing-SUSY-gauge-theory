import Step05ActualBareCoreRadialCapSiteBinding432
import Step05ActualBareHopSlackDifference432
import Step05ActualSelectedRegionConductancePartition432
import Step05ActualBareProjectionCoreRateSummable432
import Mathlib.Tactic

/-! One actual stored MID link numerical substitution used ONLY inside
the original current-region telescope. Full actual H/T/capped-D
primitive Δ, true local Strict hull witness, row/column geometry, no
new gauge law or introduced physical labels. Core-only source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeAdjointPathLipschitz851 XuGap.ActualNativeFaceSelectorBall851
open Matrix YM.CF
open scoped Matrix Matrix.Norms.L2Operator BigOperators
variable {N:ℕ+}

def actualNumericalSingleMIDReplace432 (V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2):Paper.GaugeField N:=
  fun f=>if f=e then g else V f

theorem actualSingleMIDAdjointDelta432 (V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2):
    actualBareAdjointDelta432 (actualNumericalSingleMIDReplace432 V e g) V
      (actualAdjointConductance432 g (V e)):=by
  intro f a b
  by_cases hf:f=e
  · subst f
    simpa [actualNumericalSingleMIDReplace432,actualAdjointConductance432,Matrix.sub_apply] using
      matrixEntryL2Bound (Paper.adjoint g-Paper.adjoint (V e)) a b
  · simp [actualNumericalSingleMIDReplace432,hf,actualAdjointConductance432,norm_nonneg]

theorem actualSingleMIDHDelta432 (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2):
    ‖actualBareMIDH (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDH V‖≤
      24*actualAdjointConductance432 g (V e):=
  actualBareMIDHDelta432 _ _ _ (by unfold actualAdjointConductance432;positivity)
    (actualSingleMIDAdjointDelta432 V e g)

theorem actualSingleMIDTDelta432 (V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)(g:Paper.SU2):
    ‖actualBareMIDSlack (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDSlack V‖≤
      (26*24/256:ℝ)*actualAdjointConductance432 g (V e):=
  actualBareMIDSlackDelta432 _ _ _ (by unfold actualAdjointConductance432;positivity)
    (actualSingleMIDAdjointDelta432 V e g)

theorem actualSingleMIDCappedEntryDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(V:Paper.GaugeField N)
      (e:ActualMidStoredLink432 N)(g:Paper.SU2)(k:ℕ)(p q:Paper.Component N),
      ‖actualBareMIDCappedPower k (actualNumericalSingleMIDReplace432 V e g) p q-
        actualBareMIDCappedPower k V p q‖≤
        C*((k:ℝ)*2^k*((26*24/256:ℝ)*actualAdjointConductance432 g (V e))):=by
  obtain ⟨C,hC,hcap⟩:=actualBareCoreCappedMatrixBlocksEntryDelta432
  refine ⟨C,hC,?_⟩
  intro N V e g k p q
  unfold actualBareMIDCappedPower
  exact (hcap N k _ _ p q).trans (mul_le_mul_of_nonneg_left
    (actualBareMIDSlackPowerDelta432 (actualNumericalSingleMIDReplace432 V e g) V
      (actualAdjointConductance432 g (V e)) (by unfold actualAdjointConductance432;positivity)
      (actualSingleMIDAdjointDelta432 V e g) k) hC)

theorem actualSingleMIDStrictReadEq432 (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (hA:YM.CF.Lat.Strict A rad)(V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2)(p q:Paper.Component N)
    (h:e∉actualBareHybridHull432 rad p.1 q.1):
    A (actualNumericalSingleMIDReplace432 V e g) p q=A V p q:=by
  apply hA.localU p q
  intro f hf _
  by_cases he:f=e
  · subst f
    exfalso
    apply h
    unfold actualBareHybridHull432
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,Or.inl ?_⟩
    change YM.Lattice.separation p.1 e.1≤rad at hf
    change YM.Lattice.separation p.1 e.1≤rad+2
    omega
  · simp [actualNumericalSingleMIDReplace432,he]

theorem actualSingleMIDStrictBlockDeltaHit432 (A:Paper.GaugeField N→Paper.FieldOp N)(rad:ℕ)
    (hA:YM.CF.Lat.Strict A rad)(V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2)(i j:SpinSite N)
    (hne:actualBareEncoderSpinBlock432 (A (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (A V) i j≠0):
    e∈actualBareHybridHull432 rad i.1 j.1:=by
  by_contra! h
  apply hne
  apply sub_eq_zero.mpr
  ext c d
  exact actualSingleMIDStrictReadEq432 A rad hA V e g (i.1,i.2,c) (j.1,j.2,d) h

theorem actualSingleMIDHBlockDelta432 (V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2)(i j:SpinSite N):
    ‖actualBareEncoderSpinBlock432 (actualBareMIDH (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (actualBareMIDH V) i j‖≤
       72*actualAdjointConductance432 g (V e):=by
  have hd:=actualSingleMIDHDelta432 V e g
  exact (actualBareEncoderBlockOpLe432
    (actualBareMIDH (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDH V) i j
    (24*actualAdjointConductance432 g (V e)) (by unfold actualAdjointConductance432;positivity)
    (fun p q=>(matrixEntryL2Bound _ p q).trans hd)).trans_eq (by ring)

theorem actualSingleMIDTBlockDelta432 (V:Paper.GaugeField N)
    (e:ActualMidStoredLink432 N)(g:Paper.SU2)(i j:SpinSite N):
    ‖actualBareEncoderSpinBlock432 (actualBareMIDSlack (actualNumericalSingleMIDReplace432 V e g)) i j-
      actualBareEncoderSpinBlock432 (actualBareMIDSlack V) i j‖≤
       3*((26*24/256:ℝ)*actualAdjointConductance432 g (V e)):=by
  have hd:=actualSingleMIDTDelta432 V e g
  exact actualBareEncoderBlockOpLe432
    (actualBareMIDSlack (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDSlack V) i j
    ((26*24/256:ℝ)*actualAdjointConductance432 g (V e)) (by unfold actualAdjointConductance432;positivity)
    (fun p q=>(matrixEntryL2Bound _ p q).trans hd)

theorem actualSingleMIDCappedBlockDelta432:
    ∃ C:ℝ,0≤C ∧ ∀ (N:ℕ+)(V:Paper.GaugeField N)(e:ActualMidStoredLink432 N)
      (g:Paper.SU2)(k:ℕ)(i j:SpinSite N),
      ‖actualBareEncoderSpinBlock432 (actualBareMIDCappedPower k (actualNumericalSingleMIDReplace432 V e g)) i j-
        actualBareEncoderSpinBlock432 (actualBareMIDCappedPower k V) i j‖≤
        C*((k:ℝ)*2^k*((26*24/256:ℝ)*actualAdjointConductance432 g (V e))):=by
  obtain ⟨C,hC,hE⟩:=actualSingleMIDCappedEntryDelta432
  refine ⟨3*C,by positivity,?_⟩
  intro N V e g k i j
  exact (actualBareEncoderBlockOpLe432
    (actualBareMIDCappedPower k (actualNumericalSingleMIDReplace432 V e g)-actualBareMIDCappedPower k V) i j
    (C*((k:ℝ)*2^k*((26*24/256:ℝ)*actualAdjointConductance432 g (V e))))
    (by unfold actualAdjointConductance432;positivity) (hE N V e g k)).trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualSingleMIDCappedBlockDelta432
#print axioms Step17Source.Occupied.Marked.actualSingleMIDStrictBlockDeltaHit432

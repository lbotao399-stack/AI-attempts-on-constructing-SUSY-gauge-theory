import ActualOldLocalPathJetEntryDelta432
import ActualOldPhysicalBasedBankJet432
import ActualOldFiniteConnectorPhysicalJet432
/-! Finite actual pair/connector bank entrywise weak path estimates. All
values and jets are the same exact physical stored paths. The bounds
depend only on a path length cap and physical input Lie norm cap, not
the physical period. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeCurvatureChord851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F" => ActualOldBasedMatrixBank432 I

theorem actualOldPhysicalBasedBankJetWeakBounds432
    (U:Config n)(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(b:ActualFrameInput n)
    (K:ℕ)(B ε:ℝ)(hB:0≤B)(hε:0≤ε)(hX:∀e,‖actualOldPhysicalLieInput432 b e‖≤B)
    (hLen:∀i j o,(actualOldPhysicalBasedClosedPath432 lift σ i j o).length≤K)
    (hRead:∀i j o,∀e∈actualOldJetStoredReads432 r (actualOldPhysicalBasedClosedPath432 lift σ i j o),
      ‖fundamental (U e)-(1:Mat2)‖≤ε ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤ε):
    ‖actualOldPhysicalBasedBankJet432 U r lift σ b 0-actualOldBasedFlatBank432 (I:=I)‖≤(K:ℝ)*ε ∧
    ‖actualOldPhysicalBasedBankJet432 U r lift σ b 1-
      actualOldPhysicalBasedBankJet432 (fun _=>1) r lift σ b 1‖≤(K:ℝ)^2*B*ε ∧
    ‖actualOldPhysicalBasedBankJet432 (fun _=>1) r lift σ b 1‖≤(K:ℝ)*B:=by
  have hK:0≤(K:ℝ)*ε:=by positivity
  have hK2:0≤(K:ℝ)^2*B*ε:=by positivity
  have hKB:0≤(K:ℝ)*B:=by positivity
  refine ⟨?_,?_,?_⟩
  · simp_rw [pi_norm_le_iff_of_nonneg hK]
    intro i j o k l
    let p:=actualOldPhysicalBasedClosedPath432 lift σ i j o
    have h:=actualOldLocalPathJetZeroEntryDelta432 U (fun _=>1) (actualOldPhysicalLieInput432 b) r p B ε hB hε hX
      (by intro e he; simpa [fund_one] using hRead i j o e he) k l
    have hpK:(p.length:ℝ)≤K:=by exact_mod_cast (show p.length≤K from hLen i j o)
    have h' := h.trans (mul_le_mul_of_nonneg_right hpK hε)
    change ‖pathJet U (actualOldPhysicalLieInput432 b) r p 0 k l-(1:Mat2) k l‖≤_
    rw [←actualOldPathJetFlatZero432 (actualOldPhysicalLieInput432 b) r p]
    exact h'
  · simp_rw [pi_norm_le_iff_of_nonneg hK2]
    intro i j o k l
    let p:=actualOldPhysicalBasedClosedPath432 lift σ i j o
    have h:=actualOldLocalPathJetOneEntryDelta432 U (fun _=>1) (actualOldPhysicalLieInput432 b) r p B ε hB hε hX
      (by intro e he; simpa [fund_one] using hRead i j o e he) k l
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLen i j o) 2) hB) hε)
  · simp_rw [pi_norm_le_iff_of_nonneg hKB]
    intro i j o k l
    let p:=actualOldPhysicalBasedClosedPath432 lift σ i j o
    have h:=actualPathJetPrice (fun _=>1) (actualOldPhysicalLieInput432 b) r p 1 B hB hX
    have hh:‖pathJet (fun _=>1) (actualOldPhysicalLieInput432 b) r p 1‖≤(p.length:ℝ)*B:=by simpa using h
    exact (actualOldL2EntryNormLe432 _ k l).trans (hh.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen i j o) hB))

variable {N:ℕ+}[NeZero N.val]{L J:ℕ}
local notation "P" => ActualOldFiniteConnectorBank432 L J

theorem actualOldFiniteConnectorBankJetWeakBounds432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(U:Config N.val)(b:ActualFrameInput N.val)
    (K:ℕ)(B ε:ℝ)(hB:0≤B)(hε:0≤ε)(hX:∀e,‖actualOldPhysicalLieInput432 b e‖≤B)
    (hLen:∀d i,(actualOldFiniteConnectorPathRoute432 D d i).length≤K)
    (hRead:∀d i,∀e∈actualOldJetStoredReads432 (actualOldFiniteConnectorPathStart432 D d i)
      (actualOldFiniteConnectorPathRoute432 D d i),
      ‖fundamental (U e)-(1:Mat2)‖≤ε ∧ ‖fundamental ((U e)⁻¹)-(1:Mat2)‖≤ε):
    ‖actualOldFiniteConnectorPhysicalBankJet432 D U b 0-actualOldFiniteConnectorFlatBank432 (L:=L) (J:=J)‖≤(K:ℝ)*ε ∧
    ‖actualOldFiniteConnectorPhysicalBankJet432 D U b 1-
      actualOldFiniteConnectorPhysicalBankJet432 D (fun _=>1) b 1‖≤(K:ℝ)^2*B*ε ∧
    ‖actualOldFiniteConnectorPhysicalBankJet432 D (fun _=>1) b 1‖≤(K:ℝ)*B:=by
  have hK:0≤(K:ℝ)*ε:=by positivity
  have hK2:0≤(K:ℝ)^2*B*ε:=by positivity
  have hKB:0≤(K:ℝ)*B:=by positivity
  refine ⟨?_,?_,?_⟩
  · simp_rw [pi_norm_le_iff_of_nonneg hK]
    intro d i k l
    let x:=actualOldFiniteConnectorPathStart432 D d i
    let p:=actualOldFiniteConnectorPathRoute432 D d i
    have h:=actualOldLocalPathJetZeroEntryDelta432 U (fun _=>1) (actualOldPhysicalLieInput432 b) x p B ε hB hε hX
      (by intro e he; simpa [fund_one] using hRead d i e he) k l
    have hpK:(p.length:ℝ)≤K:=by exact_mod_cast (show p.length≤K from hLen d i)
    have h' := h.trans (mul_le_mul_of_nonneg_right hpK hε)
    change ‖pathJet U (actualOldPhysicalLieInput432 b) x p 0 k l-(1:Mat2) k l‖≤_
    rw [←actualOldPathJetFlatZero432 (actualOldPhysicalLieInput432 b) x p]
    exact h'
  · simp_rw [pi_norm_le_iff_of_nonneg hK2]
    intro d i k l
    let x:=actualOldFiniteConnectorPathStart432 D d i
    let p:=actualOldFiniteConnectorPathRoute432 D d i
    have h:=actualOldLocalPathJetOneEntryDelta432 U (fun _=>1) (actualOldPhysicalLieInput432 b) x p B ε hB hε hX
      (by intro e he; simpa [fund_one] using hRead d i e he) k l
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hLen d i) 2) hB) hε)
  · simp_rw [pi_norm_le_iff_of_nonneg hKB]
    intro d i k l
    let x:=actualOldFiniteConnectorPathStart432 D d i
    let p:=actualOldFiniteConnectorPathRoute432 D d i
    have h:=actualPathJetPrice (fun _=>1) (actualOldPhysicalLieInput432 b) x p 1 B hB hX
    have hh:‖pathJet (fun _=>1) (actualOldPhysicalLieInput432 b) x p 1‖≤(p.length:ℝ)*B:=by simpa using h
    exact (actualOldL2EntryNormLe432 _ k l).trans (hh.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hLen d i) hB))
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldPhysicalBasedBankJetWeakBounds432
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorBankJetWeakBounds432

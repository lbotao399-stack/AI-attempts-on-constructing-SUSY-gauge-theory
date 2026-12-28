import XuGap.ForwardCorner
import XuGap.PairUnit

/-!
# Convergence of the rotated approximations on every fixed band

The norm cost of conjugating a single band is at most one.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Classical
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {e : GapScale} {b c d : ℝ}
  {u v : H} {D Y : ℝ → H →L[ℂ] H}
variable {L : Type} [Group L] [TopologicalSpace L] {A : LorentzAction S L} {g : L} {z : ℂ}
variable [CompleteSpace H] {U V : CoreField S.resolution.smooth} {K C : ℝ}
     {m : ℕ} (hk : 0 ≤ K) (h : EnergyLipschitz (A.momentum g⁻¹) K) (hb : K*c ≤ b)

include hk h hb in
theorem SliceTurn.forward (t : SliceTurn A g e z D Y)
    (a : CoherentSlice S e Y) (h₁ : 0 < b) (h₂ : 0 < c) :
    Y c = z • A.forwardBlock g e c (D b) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  have hf (x : H) : (A.motion g).W (A.reverseLeg g e c x) = S.cut (c*e) x :=
    A.motion_inverse g _
  have ht (x : H) : FiniteLeg S e c ((A.motion g).W (A.reverseLeg g e c x)) := by
    rw [hf]
    exact FiniteLeg.cut _ _ _ _
  have hp := t h₁ h₂ (A.reverse_fixed g e hk h hb u)
    (A.reverse_fixed g e hk h hb v) (ht u) (ht v)
  rw [hf,hf,(S.cut_band _).hermitian,← ContinuousLinearMap.mul_apply,
    ← ContinuousLinearMap.mul_apply] at hp
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,A.block_inner,← hp]
  exact congrArg (fun X : H →L[ℂ] H => ⟪u,X v⟫_ℂ) (a h₂ le_rfl).symm

include hk h in
theorem SliceTurn.limit (t : SliceTurn A g e z D Y) (hz : z ≠ 0)
    (a : CoherentSlice S e Y) (U : ℕ → CoreField S.resolution.smooth)
    (p : ∀ b, 0 < b → Tendsto (fun n => (U n).corner e b) atTop (𝓝 (D b)))
    (hc : 0 < c) :
    Tendsto (fun n => ((A.symmetry g).map (U n)).corner e c) atTop
      (𝓝 ((z⁻¹ • Y) c)) := by
  have he : K*c ≤ K*c+1 := by linarith
  have hd := t.forward hk h he a (by positivity) hc
  rw [Pi.smul_apply,hd,inv_smul_smul₀ hz]
  exact (((A.forwardBlock g e c).continuous.tendsto _).comp
    (p (K*c+1) (by positivity))).congr'
      (Eventually.of_forall fun n => A.forward_corner hk h he e (U n))

#print axioms XuGap.SliceTurn.forward
#print axioms XuGap.SliceTurn.limit

end XuGap

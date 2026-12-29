import CommonRing.WordStress
import XuGap.ActualFZStressOriginalNormalization

/-! A fixed temporal profile tested cofinally on pairs of word states suffices
for the original full stress Ward law. The physical margin is uniform in the
words, tolerance, temporal profile and spatial wall. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι) (T : HookIdx → HookIdx → ι)

theorem full_stress_ward (even : ∀ i j, Z.fields.parity (T i j) = false)
    (div : conservedStress Z T) (w : ℕ → J.resolution.smooth)
    (dense : Dense (↑(Submodule.span ℂ (range fun i => (w i : H))) : Set H))
    (test : wordStress Z T w) :
    ActualOriginalStressWard (Z := Z) (fun j => T j 0) := by
  intro a g hg
  obtain ⟨b,hb⟩ := cone_of_compact hg
  refine ⟨max 1 b,le_trans zero_le_one (le_max_left _ _),?_⟩
  intro r _ h η hη hs hm φ _ ho hz f hf j
  have hr : 1 ≤ r := by linarith [le_max_left (1:ℝ) b]
  have hbr : b < r := by linarith [le_max_right (1:ℝ) b]
  have ha : apart (hookShell r) (tsupport g) := fun x hx y hy =>
    stress_strip hbr x ⟨hx.1.1,hx.2⟩ y (hb hy)
  have hw := (probedStress Z T even div a g hg).profile_fixed hr ha hη
    (fun s he => hs s (hr.trans_lt he)) hm ho hz hf j
  exact probeWord_commute (hw.trans
    (fixed_word_charge Z T even div w dense test a g hg hb hr hbr j))

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F) (U : SpinStress V)

theorem stress_from_compact_matches (h : F.stressConserved U)
    (matchT : ∀ i j, C.represents (T i j) (upperStress U i j)) : conservedStress Z T := by
  intro i f hf
  have he (j) : Z.fields.hookOperator (T i j) (hookD j f) =
      C.stressTwo U i j (hookD j f) :=
    C.match_onHooks (matchT i j) (compact_hookD j hf)
  simp only [he,C.test_conservation U h i hf]

#print axioms XuGap.NativeSchwartz.full_stress_ward
#print axioms XuGap.NativeSchwartz.stress_from_compact_matches
end XuGap.NativeSchwartz

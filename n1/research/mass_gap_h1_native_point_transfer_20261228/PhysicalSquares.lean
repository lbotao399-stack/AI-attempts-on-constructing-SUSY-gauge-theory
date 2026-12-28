import D4Bridge.SquareRegular

/-! An equivalent estimate directly on the given smeared operator in
the physical Hilbert space. There is no auxiliary field in this test. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)

def PhysicalSquares : Prop :=
  ∀ f : SpaceTest, LocalTest 1 f →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ᶠ i in (U : Filter ℕ),
      ∀ v : H, ‖S.cut (e i*n) ((X.fields.smear a (fifthTest (he i) f)).act
          ((S.input (e i*n)).includeBand v))‖ ≤ A*(1+(n:ℝ))*‖v‖

theorem squares_iff :
    PhysicalSquares X a e U he ↔
      SquareOrder S e (fifthArray S e (X.fields.form a)) U := by
  constructor
  · intro h f hf
    obtain ⟨A,hA,ha⟩ := h f hf
    refine ⟨A,hA,fun n hn => ?_⟩
    filter_upwards [ha n hn] with i hi
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    rw [← physical_identifies X a e he hf n n i v]
    exact hi v
  · intro h f hf
    obtain ⟨A,hA,ha⟩ := h f hf
    refine ⟨A,hA,fun n hn => ?_⟩
    filter_upwards [ha n hn] with i hi
    intro v
    have hv := (sample S e (fifthArray S e (X.fields.form a)) f n n i).le_of_opNorm_le hi v
    rw [← physical_identifies X a e he hf n n i v] at hv
    exact hv

#print axioms XuGap.NativeSchwartz.PhysicalSquares
#print axioms XuGap.NativeSchwartz.squares_iff
end XuGap.NativeSchwartz

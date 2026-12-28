import D4Bridge.PhysicalSquares

/-! Finite-family fifth-order decay from order-one bounds measured
only on the original field with equal positive integer cutoffs. -/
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

def DyadicSquares : Prop :=
  ∀ u : ℕ → ℕ, StrictMono u →
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop ∧
      PhysicalSquares X a (dyadicEnergy ∘ u) U (fun i => dyadic_pos (u i))

theorem square_selection (ha : FifthBound (X.fields.form a)) (h : DyadicSquares X a) :
    DyadicRegular X a ha := by
  intro u hu
  obtain ⟨U,hU,hb⟩ := h u hu
  exact ⟨U,hU,square_regular X a _ U _ (fun i => dyadic_le_one (u i)) ha
    ((squares_iff X a _ U _).mp hb)⟩

def TailSquares : Prop :=
  ∀ f : SpaceTest, LocalTest 1 f →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ᶠ i in atTop,
      ∀ v : H, ‖S.cut (dyadicEnergy i*n) ((X.fields.smear a (fifthTest (dyadic_pos i) f)).act
        ((S.input (dyadicEnergy i*n)).includeBand v))‖ ≤ A*(1+(n:ℝ))*‖v‖

theorem tail_selection (h : TailSquares X a) : DyadicSquares X a := by
  intro u hu
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨U,hU,fun f hf => ?_⟩
  obtain ⟨A,hA,ha⟩ := h f hf
  exact ⟨A,hA,fun n hn => ((hu.tendsto_atTop).eventually (ha n hn)).filter_mono hU⟩

variable {κ : Type*} [Fintype κ] [Nonempty κ]

theorem square_tensor (b : κ → ι) (w : WardLocality X.fields)
    (h : ∀ j, FifthBound (X.fields.form (b j))) (hv : ∀ j, VacuumSmall X (b j))
    (hr : ∀ j, DyadicSquares X (b j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 :=
  regular_tensor X b w h hv (fun j => square_selection X (b j) (h j) (hr j)) δ hδ

theorem tail_tensor (b : κ → ι) (w : WardLocality X.fields)
    (h : ∀ j, FifthBound (X.fields.form (b j))) (hv : ∀ j, VacuumSmall X (b j))
    (hr : ∀ j, TailSquares X (b j)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ E in 𝓝[>] (0:ℝ), magnitude (fun j => originOp (X.fields.form (b j))) E ≤ δ * E^5 :=
  square_tensor X b w h hv (fun j => tail_selection X (b j) (hr j)) δ hδ

#print axioms XuGap.NativeSchwartz.DyadicSquares
#print axioms XuGap.NativeSchwartz.square_selection
#print axioms XuGap.NativeSchwartz.TailSquares
#print axioms XuGap.NativeSchwartz.tail_selection
#print axioms XuGap.NativeSchwartz.square_tensor
#print axioms XuGap.NativeSchwartz.tail_tensor
end XuGap.NativeSchwartz

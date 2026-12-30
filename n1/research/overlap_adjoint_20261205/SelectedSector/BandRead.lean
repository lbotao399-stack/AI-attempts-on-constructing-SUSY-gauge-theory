import SelectedSector.LocalSpectrum
import SelectedSector.AxisModes
import SelectedSector.EmptyBand

/-! Exact local spectral weight of the interval (0,d] on the
original central probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {H ι Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι} [MeasurableSpace Λ]
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution ι} {C : Common S F Λ}
variable {R : Roster C T G}


theorem Common.local_cut (C : Common S F Λ) (A : Set Λ) (hA : MeasurableSet A)
    (d : ℝ) (x : H) : C.p A (S.cut d x) = S.cut d (C.p A x) :=
  congrArg (fun B : H →L[ℂ] H => B x) (actualSectorsReadComm S (C.p A)
    (actualCommonGraph_U F C.total C.ground (actualCommonGraph_atomCovariant C.move)
      (C.p A) (C.P.graph A hA)) (energySymbol_bounded d)).eq

theorem Common.project_cut (C : Common S F Λ) (A : Set Λ) (hA : MeasurableSet A)
    (d : ℝ) (x : H) :
    ⟪C.p A x,S.cut d x⟫_ℂ = ⟪C.p A x,S.cut d (C.p A x)⟫_ℂ := by
  have he : C.p A (C.p A x) = C.p A x := by
    rw [←ContinuousLinearMap.mul_apply,C.P.meet _ _ hA hA,inter_self]
  rw [←C.local_cut A hA,←ContinuousLinearMap.adjoint_inner_left (C.p A),C.P.adjoint A hA,he]

def weight (C : Common S F Λ) (T : ∀ l, JointSpectrum (K l))
    (G : ∀ l, ContinuumFields (T l).resolution ι) (d : ℝ) (i : ℕ) (l : Λ) : ℝ :=
  ‖(T l).cut d (value (G l) (C.r i)) - (T l).cut 0 (value (G l) (C.r i))‖^2

variable (h : Sample R) (hs : ∀ᵐ l ∂C.ν, Translates (T l) (G l))
    (hΩ : ∀ᵐ l ∂C.ν, (T l).cut 0 (G l).vacuum = (G l).vacuum)
    {d : ℝ}

include h hs hΩ in
theorem Sample.weight (hd : 0 ≤ d) (A : Set Λ) (hA : MeasurableSet A) (i : ℕ) :
    Integrable (weight C T G d i) (C.ν.restrict A) ∧
    (∫ l in A, weight C T G d i l ∂C.ν) =
      ‖S.cut d (C.p A (value F (C.r i)))-S.cut 0 (C.p A (value F (C.r i)))‖^2 := by
  have ht (e : ℝ) : Read (C.ν.restrict A) (C.p A (value F (C.r i)))
      (fun l => value (G l) (C.r i)) (S.cut e (value F (C.r i)))
      (fun l => (T l).cut e (value (G l) (C.r i))) := h.spectral hs hΩ i A hA (Modes.energy e)
  have he := (ht d).sub_right (ht 0)
  have hr := integral_re he.1
  have hre (z : ℂ) : RCLike.re z = z.re := rfl
  rw [he.2,hre,inner_sub_right,C.project_cut A hA,C.project_cut A hA 0,←inner_sub_right,
    band_square S hd] at hr
  simpa only [weight,hre,band_square _ hd] using And.intro he.1.re hr

#print axioms XuGap.SelectedSector.Common.local_cut
#print axioms XuGap.SelectedSector.Common.project_cut
#print axioms XuGap.SelectedSector.weight
#print axioms XuGap.SelectedSector.Sample.weight
end XuGap.SelectedSector

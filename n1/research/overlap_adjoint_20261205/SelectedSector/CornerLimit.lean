import SelectedSector.ProductCorner
import SelectedSector.WeightedCut
import EnergyPair.OrderedSamples

/-! A single shrinking compact profile can test a signed sum. Only
convergence on the selected integer window is needed. No limit of
unbounded products on the original common space is postulated. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}

def Tracks (C : ActualRNClosureSpectrum S B v r hMem)
    (A : ℕ → CoreField S.resolution.smooth) (D : ℝ → K →L[ℂ] K) : Prop :=
  ∃ G : ℕ → CoreField C.spectrum.resolution.smooth, ∀ n : ℕ,
    (∀ j, OperatorRead C ((A j).corner physicalUnit (1+(n:ℝ)))
        ((G j).corner physicalUnit (1+(n:ℝ)))) ∧
    Tendsto (fun j => (G j).corner physicalUnit (1+(n:ℝ))) atTop (𝓝 (D (1+(n:ℝ))))

variable {A A' : ℕ → CoreField S.resolution.smooth} {D D' : ℝ → K →L[ℂ] K}

theorem Tracks.plus (w : Tracks C A D) (t : Tracks C A' D') :
    Tracks C (fun j => (A j).plus (A' j)) (D+D') := by
  obtain ⟨G,h⟩ := w
  obtain ⟨G',h'⟩ := t
  refine ⟨fun j => (G j).plus (G' j),fun n => ?_⟩
  simp only [CoreField.corner_plus,Pi.add_apply]
  exact ⟨fun j => ((h n).1 j).add ((h' n).1 j),((h n).2).add ((h' n).2)⟩

theorem Tracks.scale (w : Tracks C A D) (z : ℂ) :
    Tracks C (fun j => (A j).scaled z) (z • D) := by
  obtain ⟨G,h⟩ := w
  refine ⟨fun j => (G j).scaled z,fun n => ?_⟩
  simp only [CoreField.corner_scale,Pi.smul_apply]
  exact ⟨fun j => ((h n).1 j).smul z,((h n).2).const_smul z⟩

theorem Tracks.minus (w : Tracks C A D) (t : Tracks C A' D') :
    Tracks C (fun j => (A j).plus ((A' j).scaled (-1))) (D-D') := by
  simpa only [neg_one_smul,sub_eq_add_neg] using w.plus (t.scale (-1))

theorem keeps_cut (A : CoreField S.resolution.smooth) (c : ℝ) :
    compressed (S.cut c) (A.corner physicalUnit c) = A.corner physicalUnit c := by
  have h := A.corner_nested physicalUnit (le_refl c)
  rwa [show c * (physicalUnit:ℝ) = c from mul_one c] at h

theorem Tracks.lower (w : Tracks C A D)
    (p : ∀ n : ℕ, OperatorRead C (S.cut (1+(n:ℝ))) (C.spectrum.cut (1+(n:ℝ))))
    (m n : ℕ) (b : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop,
      ‖S.dampedCut m ((A j).corner physicalUnit) n‖ ≤ b+ε) :
    ‖C.spectrum.dampedCut m D n‖ ≤ b := by
  obtain ⟨G,g⟩ := w
  apply le_of_forall_pos_le_add
  intro ε hε
  have hg := ((C.spectrum.lower m).continuous.tendsto _).comp (g n).2
  by_contra! e
  obtain ⟨j,hj,hg'⟩ := ((h ε hε).and_eventually (hg.norm.eventually (lt_mem_nhds e))).exists
  exact (not_lt_of_ge ((((g n).1 j).lower m n (p n) (keeps_cut _ _)
    (keeps_cut _ _)).bound.trans hj)) hg'

#print axioms XuGap.SelectedSector.Tracks
#print axioms XuGap.SelectedSector.Tracks.plus
#print axioms XuGap.SelectedSector.Tracks.scale
#print axioms XuGap.SelectedSector.Tracks.minus
#print axioms XuGap.SelectedSector.keeps_cut
#print axioms XuGap.SelectedSector.Tracks.lower
end XuGap.SelectedSector

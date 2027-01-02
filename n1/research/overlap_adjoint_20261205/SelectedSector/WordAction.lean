import SelectedSector.Alphabet
import SelectedSector.Common
import XuGap.ActualCommonRNPhysicalTrueWordAction

/-! Every row is transported by the true original smeared field.
Quantifiers over the selected closure stay inside the common conull event. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H ι J Λ I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
    (A : ℕ → ActualGroundAtom F)
    {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (T : JointSpectrum Y) (u : ℕ → Y)

def Acts (E : ι → SpaceTest → Module.End ℂ T.resolution.smooth) : Prop :=
  ∀ n w, ∃ hv : T.resolution.Rapid (u (wordIndex w)),
    (E (A n).i (A n).f ⟨_,hv⟩ : Y) = u (wordIndex (n::w))

theorem Acts.values (G : ContinuumFields T.resolution ι) (hv : u 0 = G.vacuum)
    (h : Acts A T u (fun i f => (G.smear i f).act)) (w : List ℕ) :
    u (wordIndex w) = value G (w.map A) := by
  induction w with
  | nil => rw [wordIndex_nil]; exact hv
  | cons n w hw =>
    obtain ⟨hr,he⟩ := h n w
    have hu : (⟨_,hr⟩ : T.resolution.smooth) = G.word (words G (w.map A)) := Subtype.ext hw
    rw [← he,hu]
    rfl

variable [Encodable I] [Encodable J] (L : I → Momentum → Momentum)
    [MeasurableSpace Λ] (C : Common S F Λ)
    (M : ι → OriginalU06HeatFamily851 S) (b : J → ι)
    (hM : ∀ i f, (F.smear i f).act = originalU06ActualSmear851 (M i) f)
    (hLin : ∀ i, ∃ Z : Finset J, ∃ c : J → ℂ, ∀ u v : S.resolution.smooth,
      (F.form i).read 0 u v = ∑ j ∈ Z, c j * (F.form (b j)).read 0 u v)
    (B : ℕ → H →L[ℂ] H) (hB : ∀ n U, MeasurableSet U → Commute (C.p U) (B n))

local notation "B0" => originalRNPhysicalHeatSeed851 L B (M ∘ b)
local notation "D" => actualCompleteSpectralSeed S B0
local notation "w" => actualOriginalSpectralVectorRoster (S:=S) (wordBase A) B0

include hB in
theorem acts_ae :
    ∀ᵐ l ∂C.ν, ∀ h : ActualRNGramGood C.p C.P w l,
      let G := fun i j => actualCommonCentralRNGram C.p C.P (w i) (w j) l
      letI := actualGramFiberNorm G h.1 h.2
      letI := actualGramFiberInner G h.1 h.2
      letI := actualGramFiber_complete G h.1 h.2
      ∀ K : ActualRNClosureSpectrum S D (actualGramFiberBasis G h.1 h.2)
        actualRNPrimitiveRoster_step (actualCompleteSpectralReal_mem S B0),
      ∀ hRead : ∀ n, OriginalRNReadEq851 D K.R
        (S.read (originalRNPhysicalCutFamily851 L n))
        (K.spectrum.read (originalRNPhysicalCutFamily851 L n)),
      Acts A K.spectrum (actualGramFiberBasis G h.1 h.2) (fun i f =>
        (originalU06RNFullRegister851
          (originalRNPhysicalBasisActualHeat851 L B M b K hRead F hM hLin i) f).act) := by
  have ha := actualRNPhysicalTrueWordAction_ae L C.p C.P M b hM hLin C.total C.ground
    C.move C.cyclic (wordBase A) B (wordBase_zero A) hB
    (fun k => wordIndex (wordStep k).2)
    (fun k => wordIndex ((wordStep k).1 :: (wordStep k).2))
    (fun k => (A (wordStep k).1).i) (fun k => (A (wordStep k).1).f)
    (fun k => wordBase_rapid A D (wordStep k).2)
    (fun k => wordBase_cons A D (wordStep k).1 (wordStep k).2)
  filter_upwards [ha] with l hl
  intro h
  dsimp only
  intro K hRead n t
  obtain ⟨hv,he⟩ := hl h K hRead
  have ht := he (Encodable.encode (n,t))
  have hx := hv (Encodable.encode (n,t))
  simp only [wordStep_read] at hx
  refine ⟨hx,?_⟩
  simpa only [wordStep_read] using ht

#print axioms XuGap.SelectedSector.Acts
#print axioms XuGap.SelectedSector.Acts.values
#print axioms XuGap.SelectedSector.acts_ae
end XuGap.SelectedSector

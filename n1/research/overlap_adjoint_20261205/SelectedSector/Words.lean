import SelectedSector.Grid
import XuGap.ActualGroundWordTranslate
import XuGap.ActualJointMeasureCharacters

/-! Transport the original ordered list, including its literal tests
and label. Shift every test together before taking the fiber reading. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {ι : Type}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : JointSpectrum K} (G : ContinuumFields T.resolution ι)

def Translates (S : JointSpectrum H) (F : ContinuumFields S.resolution ι) : Prop :=
  ∀ i (f : SpaceTest), HasCompactSupport (⇑f : Momentum → ℂ) →
    ∀ y : Momentum, ∀ v : S.resolution.smooth,
      S.translate y ((F.smear i f).act v) =
        (F.smear i (actualTestShift y f)).act (S.translate y v)

def atom (a : ActualGroundAtom F) : ActualGroundAtom G := ⟨a.i,a.f,a.compact⟩

def words (r : List (ActualGroundAtom F)) : List (G.fields univ) :=
  (r.map (atom G)).map ActualGroundAtom.field

def value (r : List (ActualGroundAtom F)) : K := G.word (words G r)

theorem value_act (r : List (ActualGroundAtom F)) :
    value G r = (actualGroundAtomAct (r.map (atom G)) G.vacuum : K) :=
  congrArg Subtype.val (actualSectorsWord_vacuum G (words G r)).symm

theorem value_translate (h : Translates T G) (hΩ : T.cut 0 G.vacuum = G.vacuum)
    (r : List (ActualGroundAtom F)) (x : FourMomentum) :
    T.U x (value G r) = value G (r.map fun a => a.shift (jointVector x)) := by
  have hfix : T.translate (jointVector x) G.vacuum = G.vacuum :=
    Subtype.ext (T.fixed_of_ground hΩ _)
  have he := actualGroundWord_shift_act G h (r.map (atom G)) (jointVector x) G.vacuum
  rw [hfix] at he
  have ht := congrArg Subtype.val he
  rw [value_act,value_act]
  change T.U (splitPosition (jointVector x))
    (actualGroundAtomAct (r.map (atom G)) G.vacuum : K) = _ at ht
  rw [actualJointMeasure_splitVector] at ht
  simpa only [List.map_map,Function.comp_def,atom,ActualGroundAtom.shift] using ht

variable {Λ : Type} [MeasurableSpace Λ] {μ : Measure Λ}
    {Y : Λ → Type} [∀ l, NormedAddCommGroup (Y l)] [∀ l, InnerProductSpace ℂ (Y l)]
    [∀ l, CompleteSpace (Y l)]
    (U : ∀ l, JointSpectrum (Y l))
    (B : ∀ l, ContinuumFields (U l).resolution ι)

theorem moved_word (h : Translates S F) (hΩ : S.cut 0 F.vacuum = F.vacuum)
    (hs : ∀ᵐ l ∂μ, Translates (U l) (B l))
    (hv : ∀ᵐ l ∂μ, (U l).cut 0 (B l).vacuum = (B l).vacuum)
    (r : List (ActualGroundAtom F)) (x : FourMomentum)
    (hr : let w := r.map fun a => a.shift (jointVector x)
          Read μ (value F r) (fun l => value (B l) r)
            (value F w) (fun l => value (B l) w)) :
    Read μ (value F r) (fun l => value (B l) r)
      (S.U x (value F r)) (fun l => (U l).U x (value (B l) r)) := by
  let w := r.map fun a => a.shift (jointVector x)
  have he : (fun l => ⟪value (B l) r, value (B l) w⟫_ℂ) =ᵐ[μ]
      (fun l => ⟪value (B l) r, (U l).U x (value (B l) r)⟫_ℂ) := by
    filter_upwards [hs,hv] with l hl h0
    rw [value_translate (B l) hl h0]
  exact ⟨hr.1.congr he,by rw [←integral_congr_ae he,value_translate F h hΩ]; exact hr.2⟩

#print axioms XuGap.SelectedSector.Translates
#print axioms XuGap.SelectedSector.atom
#print axioms XuGap.SelectedSector.words
#print axioms XuGap.SelectedSector.value
#print axioms XuGap.SelectedSector.value_act
#print axioms XuGap.SelectedSector.value_translate
#print axioms XuGap.SelectedSector.moved_word
end XuGap.SelectedSector

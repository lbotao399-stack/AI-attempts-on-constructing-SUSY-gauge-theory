import VacuumTests.OpenSet
import XuGap.LocalTransport
import XuGap.SectorCenter

/-! Products with all test supports in the given region. For open regions every fixed finite word admits a common translation neighborhood. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

def word {R : UnitResolution H} {ι : Type} (F : ContinuumFields R ι)
    (O : Set Momentum) : List (F.fields O) → R.smooth
  | [] => F.vacuum
  | B :: w => B.val.act (word F O w)

def silent {R : UnitResolution H} {ι : Type} (F : ContinuumFields R ι)
    (O : Set Momentum) (u : H) : Prop :=
  ∀ w : List (F.fields O), ⟪u,(word F O w : H)⟫_ℂ = 0

theorem shifts_inside {K O : Set Momentum} (hk : IsCompact K) (ho : IsOpen O)
    {x : Momentum} (hx : translated x K ⊆ O) :
    ∀ᶠ y : Momentum in 𝓝 x, translated y K ⊆ O := by
  let A := {p : Momentum × Momentum | p.1+p.2 ∈ O}
  have ha : IsOpen A := ho.preimage (continuous_fst.add continuous_snd)
  have hb : K ×ˢ ({x} : Set Momentum) ⊆ A := by
    rintro ⟨u,t⟩ ⟨hu,ht⟩
    change t = x at ht
    subst t
    exact hx (show u+x-x ∈ K by simpa)
  obtain ⟨V,W,_,hw,hv,ht,he⟩ := generalized_tube_lemma hk isCompact_singleton ha hb
  filter_upwards [hw.mem_nhds (ht (mem_singleton x))] with y hy
  intro z hz
  have h : z-y+y ∈ O := he (show (z-y,y) ∈ V ×ˢ W from ⟨hv hz,hy⟩)
  rwa [sub_add_cancel] at h

variable {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] (Z : ContinuumSector J Λ ι)
    {O : Set Momentum}

theorem moving_word (ho : IsOpen O) (w : List (Z.fields.fields O)) :
    ∀ᶠ x : Momentum in 𝓝 0, ∃ w' : List (Z.fields.fields O),
      J.translate x (word Z.fields O w) = word Z.fields O w' := by
  induction w with
  | nil => exact Eventually.of_forall (fun x => ⟨[],Z.translated_vacuum x⟩)
  | cons A w ih =>
    obtain ⟨i,f,hf,hs,e⟩ := A.property
    have h0 : translated 0 (tsupport f) ⊆ O := by simpa [translated] using hs
    filter_upwards [ih,shifts_inside hf ho h0] with x hx ht
    obtain ⟨w',hw⟩ := hx
    obtain ⟨u,hu,hsu,he⟩ := translated_test x f hf
    let B : Z.fields.fields O := ⟨Z.fields.smear i u,i,u,hu,hsu.trans ht,rfl⟩
    refine ⟨B :: w',?_⟩
    rw [word,word,e,← Z.smear_shift x i f u hf hu he,hw]

#print axioms XuGap.VacuumTests.word
#print axioms XuGap.VacuumTests.silent
#print axioms XuGap.VacuumTests.shifts_inside
#print axioms XuGap.VacuumTests.moving_word

end XuGap.VacuumTests

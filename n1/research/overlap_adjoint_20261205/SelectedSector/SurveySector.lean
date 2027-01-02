import SelectedSector.CommonSurvey
import SelectedSector.TwoPoint
import SelectedSector.OddProbe

/-! Simultaneous sector data, including the closed charge graphs,
the scalar-square identity and stress calibration on the same
physical fields. No hypothesis about a selected representation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H W L I J Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    [Encodable I] [Encodable J] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ}
variable {D : Heat F L I J} {X : ℕ → ActualGroundAtom F}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J₀ : Current Q bar s}
    {Z : Catalogue W} {a : OriginalRealCompactTest} {R : Bundle D X C}

variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
    {I₀ : Labels b q bar} {X₀ : Sites} {g : G}

variable (h : CommonSurvey R J₀ Z a) (N : Laws J₀ F)

include h in
theorem CommonSurvey.read (ha : (∫ x, a.val x) = 1) :
    C.rn (single F (false,s) a) =ᵐ[C.ν] (fun l => point (R.raw l).fields (false,s)) :=
  (R.roster.carries_vacuum.mixed h.scalar).trans (Eventually.of_forall fun l =>
    smear_point (R.raw l).translates (R.raw l).ground _ a ha)

def Registered (R : Bundle D X C) (N : Laws J₀ F) (ξ : ℂ) (l : Λ) : Prop :=
  ∃ (hd : Separated (R.raw l).fields) (e : Eligible C (R.spectrum l) (R.raw l).fields),
    let n := R.laws N l hd
    Reconstruction C (n.sector e) Q bar ∧ J₀.calibrated (n.sector e).fields ∧
    (n.registry e).scalar (false,s) = point (R.raw l).fields (false,s) ∧
    (n.registry e).scalar (false,s) ^ 2 = ξ

variable [TopologicalSpace.SeparableSpace L]

include h in
theorem CommonSurvey.registered (ha : (∫ x, a.val x) = 1)
    (u : Correlations F s I₀ P g X₀) :
    ∀ᵐ l ∂C.ν, Registered R N ξ l := by
  filter_upwards [h.calibrated N,h.read ha,u.square (C:=C) N.tags J₀.chiral ha]
    with l ht he hsq
  obtain ⟨hd,e,_,hc⟩ := ht
  let n := R.laws N l hd
  have hg := actualRNSelectedGood (R.raw l).fields (R.raw l).A (R.raw l).a (R.raw l).z
    ((R.raw l).bare n.odd) (fun i => words (R.raw l).fields (C.r i)) e.dense e.word
  exact ⟨hd,e,⟨n.pure e,word_charges C (n.sector e) e (R.raw l).translates n.tags,
    closed_algebra (n.sector e) n.state hg.generator⟩,hc,rfl,
    (congrArg (· ^ 2) he.symm).trans hsq⟩

#print axioms XuGap.SelectedSector.CommonSurvey.read
#print axioms XuGap.SelectedSector.Registered
#print axioms XuGap.SelectedSector.CommonSurvey.registered
end XuGap.SelectedSector

import SelectedSector.Distinguish
import SelectedSector.PrimaryCharges

/-! One choice of the heat alphabet. It carries both the physical
responses and the three ordered words at the actual stress wall. -/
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

structure CommonSurvey (R : Bundle D X C) (J₀ : Current Q bar s) (Z : Catalogue W)
    (a : OriginalRealCompactTest) : Prop where
  sample : Sample R.roster
  scalar : R.roster.carries (single F (false,s) a) (fun l => single (R.raw l).fields (false,s) a)
  stress : R.roster.stress J₀ Z
  span : Submodule.span ℂ (range Z.label) = ⊤
  separate : ∀ᵐ l ∂C.ν, Separated (R.raw l).fields

variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.commonSurvey (D : Heat F L I J) (B : Tags F Q bar) (w : WeakWall C J₀ Z)
    (a : OriginalRealCompactTest) (M : CommonTests F Z) :
    ∃ X : ℕ → ActualGroundAtom F, ∃ R : Bundle D X C, CommonSurvey R J₀ Z a := by
  obtain ⟨extra,he⟩ := M.list
  obtain ⟨X,R,h⟩ := D.survey B w a extra
  refine ⟨X,R,h.sample,h.scalar,h.stress,M.span,
    M.separate (R:=R.roster) (R.tags B) (fun l => (R.facts l).links.star) ?_⟩
  intro k n i j
  obtain ⟨t,ht⟩ := he k n i j
  rw [←ht]
  exact h.further t

variable (h : CommonSurvey R J₀ Z a) (N : Laws J₀ F)

omit [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L] in
include h N in
theorem CommonSurvey.calibrated :
    ∀ᵐ l ∂C.ν, Separated (R.raw l).fields ∧
      Eligible C (R.spectrum l) (R.raw l).fields ∧
      (R.raw l).odd ∧ J₀.calibrated (R.raw l).fields := by
  filter_upwards [h.separate,h.sample.eligible,h.stress.selected Z N.tags] with l hd he ht
  let n := R.laws N l hd
  exact ⟨hd,he,n.odd,ht he (n.sector he).raised_adjoint n.tags (Z.generated n.tags h.span)⟩

#print axioms XuGap.SelectedSector.CommonSurvey
#print axioms XuGap.SelectedSector.Heat.commonSurvey
#print axioms XuGap.SelectedSector.CommonSurvey.calibrated
end XuGap.SelectedSector

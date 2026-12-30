import SelectedSector.TrimEvent
import SelectedSector.TrivialGrade
import SelectedSector.HeatSample

/-! Identify the maximal positive part carrying nontrivial pure
sectors, modulo null sets. Its complement consists entirely of
zero-energy vectors on the original Hilbert space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

variable {H W L Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)]
    [∀ l, InnerProductSpace ℂ (K l)] [∀ l, CompleteSpace (K l)]
    {T : ∀ l, JointSpectrum (K l)} {U : ∀ l, Raw (T l) W L}
    {R : Roster C T (fun l => (U l).fields)}
variable (h : Sample R) (hp : ∀ l, (U l).fields.parity = F.parity)

structure Live (C : Common S F Λ) (U : ∀ l, Raw (T l) W L) (A : Set Λ) : Prop where
  measurable : MeasurableSet A
  positive : 0 < C.ν A
  eligible : ∀ l ∈ A, Eligible C (T l) (U l).fields
  odd : ∀ l ∈ A, (U l).odd
  exact : ∀ B, MeasurableSet B → (S.cut 0 * C.p B = C.p B ↔ C.ν (B ∩ A) = 0)

theorem Live.outside {A : Set Λ} (h : Live C U A) : S.cut 0 * C.p Aᶜ = C.p Aᶜ :=
  (h.exact _ h.measurable.compl).mpr (by simp)

include h hp in
theorem Sample.live (B : ActualOperators8Labels F)
    (ho : ∃ v : S.resolution.smooth, v ≠ 0 ∧ F.grade.core v = -v) :
    ∃ A, Live C U A := by
  obtain ⟨A,hA,hM,ha,hb⟩ := trim_event (h.odd_event hp) (h.odd_positive hp ho) h.eligible
  refine ⟨A,hA,hM,fun _ hl => (ha _ hl).2,fun _ hl => (ha _ hl).1,?_⟩
  intro V hV
  exact (C.grade_ground V hV B).symm.trans ((h.odd_support hp V hV).trans (hb V hV))

variable {I J : Type} [Encodable I] [Encodable J]
variable [MeasurableSpace L] [IsTopologicalGroup L] [BorelSpace L] [LocallyCompactSpace L]
    [T2Space L] [SecondCountableTopology L]

theorem Heat.live (D : Heat F L I J) (C : Common S F Λ) (B : ActualOperators8Labels F) :
    ∃ X : ℕ → ActualGroundAtom F, ∃ R : Bundle D X C, Sample R.roster ∧ ∃ A, Live C R.raw A := by
  obtain ⟨X,R,h⟩ := D.sample C B
  exact ⟨X,R,h,h.live (fun l => (R.facts l).links.parity) B D.state⟩

#print axioms XuGap.SelectedSector.Live
#print axioms XuGap.SelectedSector.Live.outside
#print axioms XuGap.SelectedSector.Sample.live
#print axioms XuGap.SelectedSector.Heat.live
end XuGap.SelectedSector

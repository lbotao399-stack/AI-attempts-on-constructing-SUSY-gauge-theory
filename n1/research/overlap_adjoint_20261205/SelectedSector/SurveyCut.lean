import SelectedSector.Exhaustion

/-! Use just the one ground vector identity when registering the
scalar. This accepts measurements independent of the route used
to prove it. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2600000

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


variable [TopologicalSpace.SeparableSpace L]
include h in
theorem CommonSurvey.of_cut (ha : (∫ x, a.val x) = 1)
    (sq : S.cut 0 (ordered F (false,s) a a) = ξ • (F.vacuum:H)) :
    ∀ᵐ l ∂C.ν, Registered R N ξ l := by
  filter_upwards [h.calibrated N,h.read ha,C.same_square _ (N.tags.chiral s J₀.chiral) a ha ξ sq]
    with l ht he hsq
  obtain ⟨hd,e,_,hc⟩ := ht
  let n := R.laws N l hd
  have hg := actualRNSelectedGood (R.raw l).fields (R.raw l).A (R.raw l).a (R.raw l).z
    ((R.raw l).bare n.odd) (fun i => words (R.raw l).fields (C.r i)) e.dense e.word
  exact ⟨hd,e,⟨n.pure e,word_charges C (n.sector e) e (R.raw l).translates n.tags,
    closed_algebra (n.sector e) n.state hg.generator⟩,hc,rfl,
    (congrArg (· ^ 2) he.symm).trans hsq⟩


omit [TopologicalSpace.SeparableSpace L] in
theorem Exhaustion.conull (u : Exhaustion R N ξ) :
    ∀ᵐ l ∂C.ν, ∃ d, RegisteredGap R N ξ d l := by
  obtain ⟨A,_,ha,he,_⟩ := u
  filter_upwards [he] with l hl
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show l ∈ ⋃ n, A n from Eq.mpr hl (mem_univ l))
  exact ⟨_,(ha n).2 l hn⟩

omit [TopologicalSpace.SeparableSpace L] in
theorem Exhaustion.above (u : Exhaustion R N ξ) {c : ℝ} (hc : c < 1) :
    ∃ A, c < C.ν.real A ∧ ∃ d, PatchGap C R.raw J₀ ξ A d ∧ ∀ l ∈ A, RegisteredGap R N ξ d l := by
  obtain ⟨A,_,ha,_,ht⟩ := u
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds hc)).exists
  exact ⟨A n,hn,_,ha n⟩

#print axioms XuGap.SelectedSector.CommonSurvey.of_cut
#print axioms XuGap.SelectedSector.Exhaustion.conull
#print axioms XuGap.SelectedSector.Exhaustion.above
end XuGap.SelectedSector

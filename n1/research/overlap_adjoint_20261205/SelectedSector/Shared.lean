import SelectedSector.PatchGap
import SelectedSector.LargeSet

/-! A large measurable component with the exact spectrum and
one positive threshold on every retained sector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2400000


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Λ : Type} [MeasurableSpace Λ] {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {K : Λ → Type}
    [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {S₁ : ∀ l, JointSpectrum (K l)}
    {U : ∀ l, Raw (S₁ l) W L}
    {D₀ : Roster C S₁ (fun l => (U l).fields)}
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s} {ξ : ℂ}


theorem Sample.shared (h : Sample D₀) {M : Set Λ} (hM : MeasurableSet M)
    {q₀ : ℝ} (hq : q₀ < C.ν.real M) (he : ∀ᵐ l ∂C.ν, l ∈ M → Realized (U l) C J ξ) :
    ∃ A₁ ⊆ M, q₀ < C.ν.real A₁ ∧ ∃ δ, PatchGap C U J ξ A₁ δ := by
  obtain ⟨B,hB,hb,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp he)
  have hn : ∀ᵐ l ∂C.ν, l ∉ B := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using h0
  have hm : M \ B =ᵐ[C.ν] M := by
    filter_upwards [hn] with l hl
    exact propext (show l ∈ M \ B ↔ l ∈ M from ⟨fun h => h.1,fun h => ⟨h,hl⟩⟩)
  rw [←measureReal_congr hm] at hq
  have hr (l) (hl : l ∈ M \ B) : Realized (U l) C J ξ := by
    by_contra hx
    exact hl.2 (hB (fun hs => hx (hs hl.1)))
  obtain ⟨A,hA,ha,hu,d,hd,hz,_⟩ := h.large
    (Eventually.of_forall fun l => (U l).translates)
    (Eventually.of_forall fun l => (U l).ground) (hM.diff hb) hq
    (Eventually.of_forall fun l hl => (hr l hl).exists_energy)
  exact ⟨A,fun _ h => (hA h).1,hu,d,h.patch ha hd (fun l hl => hr l (hA hl)) hz⟩

#print axioms XuGap.SelectedSector.Sample.shared
end XuGap.SelectedSector

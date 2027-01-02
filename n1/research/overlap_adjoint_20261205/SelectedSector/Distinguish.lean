import SelectedSector.CommonTests
import SelectedSector.Survey

/-! First take the common conull set of all countably many scalar
limits. Only inside that set use linearity with arbitrary complex
coefficients. This includes coefficients depending on the sector. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} {D : Catalogue W} {a : OriginalRealCompactTest}
variable {K : Λ → Type} [∀ l, NormedAddCommGroup (K l)] [∀ l, InnerProductSpace ℂ (K l)]
    [∀ l, CompleteSpace (K l)] {T : ∀ l, JointSpectrum (K l)}
    {G : ∀ l, ContinuumFields (T l).resolution (Bool × W)} {R : Roster C T G}

theorem limit_on_span (D : Catalogue W) (hs : Submodule.span ℂ (range D.label) = ⊤)
    (f : ℕ → W →ₗ[ℂ] ℂ) (z : W →ₗ[ℂ] ℂ)
    (ht : ∀ i, Tendsto (fun n => f n (D.label i)) atTop (𝓝 (z (D.label i)))) (w : W) :
    Tendsto (fun n => f n w) atTop (𝓝 (z w)) := by
  have hw : w ∈ Submodule.span ℂ (range D.label) := by rw [hs]; exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem v hv => obtain ⟨i,rfl⟩ := hv; exact ht i
  | zero => simp only [map_zero]; exact tendsto_const_nhds
  | add v u _ _ hv hu => simpa only [map_add] using hv.add hu
  | smul c v _ hv => simpa only [map_smul] using hv.const_smul c

variable (M : CommonTests F D)

theorem CommonTests.separate (B : ∀ l, Tags (G l) Q bar)
    (hd : ∀ l, (G l).conjugate = F.conjugate) (hc : M.carries R) :
    ∀ᵐ l ∂C.ν, Separated (G l) := by
  have he := ae_all_iff.2 fun k => ae_all_iff.2 fun i => M.reads B hd hc k i
  filter_upwards [he] with l hl
  intro w hw
  apply M.detect
  intro k
  have h := limit_on_span D M.span (fun n => (M.test k n).read (B l)) (M.target k) (hl k) w
  apply tendsto_nhds_unique h
  simp only [ProbeSum.vanish _ (B l) hw]
  exact tendsto_const_nhds

theorem CommonTests.list :
    ∃ extra : ℕ → List (ActualGroundAtom F), ∀ k n i j,
      ∃ t, extra t = ((M.test k n).row j).word (D.label i) := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (ℕ × ℕ × ℕ × ℕ)
  refine ⟨fun t => ((M.test (r t).1 (r t).2.1).row (r t).2.2.2).word
    (D.label (r t).2.2.1),?_⟩
  intro k n i j
  obtain ⟨t,ht⟩ := hr (k,n,i,j)
  exact ⟨t,by simp only [ht]⟩

#print axioms XuGap.SelectedSector.limit_on_span
#print axioms XuGap.SelectedSector.CommonTests.separate
#print axioms XuGap.SelectedSector.CommonTests.list
end XuGap.SelectedSector

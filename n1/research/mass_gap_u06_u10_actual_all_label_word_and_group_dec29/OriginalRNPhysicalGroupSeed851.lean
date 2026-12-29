import XuGap.OriginalRNPhysicalHeatRoster851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Topology Filter
variable {H K ι I L:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [Encodable ι] [Encodable I] [Group L] [TopologicalSpace L]
 {S:JointSpectrum H} (P:I→Momentum→Momentum)
 (M:ι→OriginalU06HeatFamily851 S) (B:ℕ→H→L[ℂ]H)
 (W:L→H≃ₗᵢ[ℂ]H) (g:I→L) (A:ℕ→H→L[ℂ]H)
abbrev OriginalRNGroupIndex851 (I:Type):=ℕ⊕(ℕ⊕(I⊕(I×ℕ)))
def originalRNGroupEval851:OriginalRNGroupIndex851 I→H→L[ℂ]H
 | .inl n=>B n
 | .inr (.inl n)=>A n
 | .inr (.inr (.inl i))=>W (g i)
 | .inr (.inr (.inr (i,n)))=>(W (g i):H→L[ℂ]H)*A n
def originalRNGroupSeed851 (n:ℕ):H→L[ℂ]H:=
  originalRNGroupEval851 B W g A ((Encodable.decode n).getD (.inl 0))
omit [CompleteSpace H] [Group L] [TopologicalSpace L] in
theorem originalRNGroupSeed_code851 (e:OriginalRNGroupIndex851 I):
    originalRNGroupSeed851 B W g A (Encodable.encode e)=originalRNGroupEval851 B W g A e:=by
  simp [originalRNGroupSeed851,Encodable.encodek]
omit [CompleteSpace H] [Group L] [TopologicalSpace L] in
theorem originalRNGroupSeed_center851 (Z:H→L[ℂ]H) (hB:∀ n,Commute Z (B n))
    (hA:∀ n,Commute Z (A n)) (hW:∀ l,Commute Z (W l:H→L[ℂ]H)) (n:ℕ):
    Commute Z (originalRNGroupSeed851 B W g A n):=by
  unfold originalRNGroupSeed851
  generalize (Encodable.decode (α:=OriginalRNGroupIndex851 I) n).getD (.inl 0)=e
  rcases e with n|(n|(i|⟨i,n⟩))
  · exact hB n
  · exact hA n
  · exact hW (g i)
  · exact (hW (g i)).mul_right (hA n)
-- The literal complete physical heat roster is formed from the augmented group seed.
local notation "Bg" => originalRNGroupSeed851 B W g A
local notation "D" => actualCompleteSpectralSeed S (originalRNPhysicalHeatSeed851 P Bg M)
def originalRNGroupCompleteCode851 (e:OriginalRNGroupIndex851 I):ℕ:=
  actualCompleteSpectralOldCode
    (Encodable.encode (.inl (originalU06SeedCode851 (.inl (Encodable.encode e):OriginalU06HeatSeedIndex851 ι)):ℕ⊕OriginalRNPhysicalCutIndex851 I))
omit [Group L] [TopologicalSpace L] in
theorem originalRNGroupCompleteRead851 (e:OriginalRNGroupIndex851 I):
    D (originalRNGroupCompleteCode851 (ι:=ι) e)=originalRNGroupEval851 B W g A e:=by
  unfold originalRNGroupCompleteCode851
  rw [actualCompleteSpectralOld_read]
  change originalRNPhysicalCutSeed851 P S (originalU06AlgebraSeed851 Bg M) _=_
  rw [originalRNPhysicalCutSeedOld851,originalU06Seed_old851,originalRNGroupSeed_code851]
omit [Group L] in
theorem originalRNGroupDenseMem851 (l:L) (n:ℕ) (hg:DenseRange g)
    (hC:Continuous (fun l:L=>(W l:H→L[ℂ]H)*A n)):
    (W l:H→L[ℂ]H)*A n∈closure (range D):=by
  have hc:Set.range g⊆(fun l:L=>(W l:H→L[ℂ]H)*A n)⁻¹'closure (range D):=by
    rintro _ ⟨i,rfl⟩
    apply subset_closure
    exact ⟨originalRNGroupCompleteCode851 (ι:=ι) (.inr (.inr (.inr (i,n)))),
      originalRNGroupCompleteRead851 P M B W g A _⟩
  have h:= closure_minimal hc (isClosed_closure.preimage hC)
  rw [hg.closure_range] at h
  exact h (mem_univ l)
#print axioms originalRNGroupSeed_code851
#print axioms originalRNGroupSeed_center851
#print axioms originalRNGroupCompleteRead851
#print axioms originalRNGroupDenseMem851
end
end XuGap.NativeSchwartz

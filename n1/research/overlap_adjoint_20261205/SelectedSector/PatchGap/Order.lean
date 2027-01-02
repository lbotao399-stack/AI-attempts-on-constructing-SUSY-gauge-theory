import PhysicalWindows.Stencil

/-! A square from the ordered axial telescope is already a physical positive plaquette. Its first direction strictly precedes the second. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
  ActualNativeSignedRootedPredictor851
variable {B Kf Kc Kt : ℕ} {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

theorem positive_read {p : CurlRead n} {x : Site n} {j : Fin 4} {t : List (Fin 4)}
    (h : p ∈ curlReads x j t) : p.2.1 = j ∧ p.2.2 ∈ t := by
  induction t generalizing x with
  | nil => simp [curlReads] at h
  | cons i t ih =>
    rw [curlReads,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl,List.mem_cons_self⟩
    exact ⟨(ih h).1,List.mem_cons_of_mem _ (ih h).2⟩

theorem tail_order (a : Fin 4 → ℕ) (i j : Fin 4) (h : i ∈ axisTail a j) : j < i := by
  fin_cases j <;> fin_cases i <;> simp [axisTail,List.mem_replicate] at h ⊢

theorem ordered {p : CurlRead n} {R : Finset (Link n)} {base : Site n}
    (h : p ∈ axialPatchCurls base R) : p.2.1 < p.2.2 := by
  obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp h
  obtain ⟨v,m⟩ := positive_read (List.mem_toFinset.mp hf)
  rw [v]
  exact tail_order _ _ _ m

theorem ordered_patch (h : Stencil active B Kf Kc Kt e P Q) (p : CurlRead n)
    (hp : p ∈ P) : p.2.1 < p.2.2 := by
  cases h <;> exact ordered hp

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.positive_read
#print axioms XuGap.PatchGap.tail_order
#print axioms XuGap.PatchGap.ordered
#print axioms XuGap.PatchGap.ordered_patch

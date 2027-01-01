import Step05ActualNativeWeakRootedModelCompactOrder432

/-! Actual rooted factor formula at a genuine local based branch,
with separate physical path price. Input may be sparse external coarse
and scalar fine mark. Uniform fixed color outer factors and true
member contraction; no factor depending on frame roster. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix.Norms.L2Operator ContDiff Topology BigOperators

theorem rawTopNativeLocalRootedJetPrice432(K:ℕ):
    ∃C:ℝ,1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀(E:Type)[NormedAddCommGroup E][NormedSpace ℝ E],∀(z:E→FrameVec I)(W:E→Mat2)(p:E)(i0 i:I),
      ContDiffAt ℝ K z p→‖z p‖≤1→ContDiffAt ℝ K W p→∀D:ℝ,1≤D→
      (∀k:ℕ,1≤k→k≤K→‖iteratedFDeriv ℝ k z p‖≤D^k)→
      (∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k W p‖≤D^k)→
      let F:=fun a=>rawTopNativeFixedColorFactor432 false (rawTopNativeWeakFrameMemberRead432 i0 (z a))*
        rawTopNativeFixedColorFactor432 true (rawTopNativeWeakFrameMemberRead432 i (z a))*W a
      ContDiffAt ℝ K F p∧∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k F p‖≤(C*D)^k:=by
  obtain ⟨B,hB,hExp⟩:=rawTopNativeFixedColorComposeOrder432 K
  refine ⟨3*B,by linarith,?_⟩
  intro I _ _ _ E _ _ z W p i0 i hz hz0 hW D hD hZJet hWJet F
  let F0:=rawTopNativeFixedColorFactor432 false∘rawTopNativeWeakFrameMemberRead432 i0∘z
  let F1:=rawTopNativeFixedColorFactor432 true∘rawTopNativeWeakFrameMemberRead432 i∘z
  let A:=B*D
  have hA:1≤A:=one_le_mul_of_one_le_of_one_le hB hD
  have hMember(j:I):ContDiffAt ℝ K (rawTopNativeWeakFrameMemberRead432 j∘z) p∧
      ‖rawTopNativeWeakFrameMemberRead432 j (z p)‖≤1∧∀k:ℕ,1≤k→k≤K→
      ‖iteratedFDeriv ℝ k (rawTopNativeWeakFrameMemberRead432 j∘z) p‖≤D^k:=by
    let L:=rawTopNativeWeakFrameMemberRead432 j
    refine ⟨L.contDiff.contDiffAt.comp _ hz,?_,?_⟩
    · exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeWeakFrameMemberNorm432 j)).trans hz0)
    · intro k hk hkK
      refine (L.norm_iteratedFDeriv_comp_left hz (x:=p) (n:=k) (by exact_mod_cast hkK)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeWeakFrameMemberNorm432 j)).trans (hZJet k hk hkK)
  have h0:=hMember i0
  have h1:=hMember i
  have hF0:=hExp E (rawTopNativeWeakFrameMemberRead432 i0∘z) p false h0.2.1 h0.1 D hD h0.2.2
  have hF1:=hExp E (rawTopNativeWeakFrameMemberRead432 i∘z) p true h1.2.1 h1.1 D hD h1.2.2
  let fs:List (E→Mat2):=[F0,F1,W]
  have hfs:∀f∈fs,ContDiffAt ℝ K f p:=by
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hF0.1
    · exact hF1.1
    · exact hW
  have hJet:∀f∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f p‖≤A^k:=by
    intro f hf k hk
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hF0.2 k hk
    · exact hF1.2 k hk
    · exact (hWJet k hk).trans (pow_le_pow_left₀ (by positivity) (by unfold A;nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0≤D by linarith)]) _)
  have he:F=rawTopNativeOrderedFunctionProduct432 fs:=by
    funext a
    unfold F fs F0 F1
    simp [rawTopNativeOrderedFunctionProduct432,mul_assoc]
  rw [he]
  refine ⟨rawTopNativeOrderedFunctionProductContDiffAtOrder432 K fs p hfs,?_⟩
  intro k hk
  have h:=rawTopNativeOrderedLocalProductDerivativePriceOrder432 K fs p A (by linarith) hfs hJet k hk
  simpa only [fs,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat,A,mul_assoc] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalRootedJetPrice432

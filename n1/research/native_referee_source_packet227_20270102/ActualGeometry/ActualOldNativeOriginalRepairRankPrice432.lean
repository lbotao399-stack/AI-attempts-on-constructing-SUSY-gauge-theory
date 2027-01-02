import ActualOldNativeOriginalOneMeshAdjust432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01
 ActualNativeCurvatureChord851 ActualRepairReferenceCell851 ActualRepairReferenceSchedule851
noncomputable section

/-- Exact fixed dimension schedule. The fitted cell price is two net
errors above the already adjusted lower boundary; the next adjusted
price pays actual finite ratio fill. Chosen before C0, ALL periods,
fields, cell tables and original random instructions. -/
theorem actualRepairMeshPriceSequences432 (κ:ℝ)(hκ:0≤κ):
    ∃R B:ℕ  →  ℝ,(∀ k,0≤B k)∧(∀ k,1≤R k)∧
      (∀ k,B k≤B (k+1))∧(∀ k,B k+2≤R k)∧
      ∀ (k n:ℕ) [NeZero n] (Cell:Type)
      (C:CellComplex (n:=n) (Cell:=Cell))(owner:ActualFiniteSU2OverlapU01.Site n  →  Cell)
      (vert:Cell  →  Set (ActualFiniteSU2OverlapU01.Site n))(c:Cell)(P:Rect)
      (G:ActualRepairOneMesh432 C owner vert c P)(C0:ℕ),
      0<C0  →  dim P≤3  → 
      (∀ j∈active P,(C0:ℤ)≤P.hi j-P.lo j)  → 
      (∀ j∈active P,(actualBoundaryWidth432 P j:ℝ)≤4*κ*C0)  → 
      ∀ (V:ActualFiniteSU2OverlapU01.Config n)(f H:ActualFiniteSU2OverlapU01.Site n  →  SU2),
      fit C V c f (R k/C0)  →  boundaryFit C V c H (B k/C0)  → 
      ∃g:ActualFiniteSU2OverlapU01.Site n  →  SU2,
        fit C V c g (B (k+1)/C0) ∧ ∀ x∈vert c,owner x≠c  →  g x=H x:=by
  classical
  let NN:Type:={b:ℝ // 0≤b}
  let D:NN  →  ℝ:=fun b=>Classical.choose (actualRepairOneMeshAdjust432
    (b.val+2) b.val κ (by linarith [b.property]) b.property hκ)
  let step:NN  →  NN:=fun b=>⟨max b.val (b.val+2+D b),le_trans b.property (le_max_left _ _)⟩
  let Bs:ℕ  →  NN:=Nat.rec ⟨0,le_rfl⟩ (fun _ b=>step b)
  let B:ℕ  →  ℝ:=fun k=>(Bs k).val
  let R:ℕ  →  ℝ:=fun k=>B k+2
  have hB:∀ k,0≤B k:=fun k=>(Bs k).property
  have hR:∀ k,1≤R k:=fun k=>by have hh:=hB k;dsimp [R];linarith
  have hStep:∀ k,B (k+1)=max (B k) (R k+D (Bs k)):=by intro k;rfl
  refine ⟨R,B,hB,hR,fun k=>by rw [hStep];exact le_max_left _ _,fun k=>le_rfl,?_⟩
  intro k n inst Cell C owner vert c P G C0 hC0 hdim hlo hhi V f H hf hh
  have hC0R:(0:ℝ)<C0:=by exact_mod_cast hC0
  have hD:=Classical.choose_spec (actualRepairOneMeshAdjust432
    ((Bs k).val+2) (Bs k).val κ (by linarith [(Bs k).property]) (Bs k).property hκ)
  obtain ⟨g,hg,hAg⟩:=hD.2 n Cell C owner vert c P G C0 hC0 hdim hlo hhi V f H hf hh
  refine ⟨g,?_ ,hAg⟩
  intro e he
  apply (hg e he).trans
  apply div_le_div_of_nonneg_right _ hC0R.le
  change R k+D (Bs k)≤B (k+1)
  exact (hStep k).symm ▸ le_max_right _ _

#print axioms actualRepairMeshPriceSequences432
end
end XuGap.ActualRepairRectCuts432

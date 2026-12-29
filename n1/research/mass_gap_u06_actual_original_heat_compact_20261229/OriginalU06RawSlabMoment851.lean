import XuGap.OriginalU06RawSlabColumn851
import XuGap.OriginalCoreColumnMoments944
namespace XuGap.NativeSchwartz
open scoped InnerProductSpace
noncomputable section
variable {V H:Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (R:V→ₗ[ℂ]H) (A B:Module.End ℂ V)
  (hAdj:∀ u v:V,⟪R (A u),R v⟫_ℂ=⟪R u,R (B v)⟫_ℂ)

theorem originalU06RawSlabGram_read851 (v:V):
    coreColumnGram944 (originalU06RawSlabColumn851 R A B hAdj)
      (R.rangeRestrict v)=R.rangeRestrict ((B*A) v):=by
  unfold coreColumnGram944
  rw [Module.End.mul_apply,originalU06RawSlabColumn_read851,
      originalU06RawSlabColumn_backRead851,Module.End.mul_apply]

theorem originalU06RawSlabGramPow_read851 (n:ℕ) (v:V):
    ((coreColumnGram944 (originalU06RawSlabColumn851 R A B hAdj))^n)
      (R.rangeRestrict v)=R.rangeRestrict (((B*A)^n) v):=by
  induction n generalizing v with
  | zero=>simp
  | succ n ih=>
    rw [pow_succ',Module.End.mul_apply,ih,originalU06RawSlabGram_read851,
      pow_succ',Module.End.mul_apply]
    simp only [Module.End.mul_apply]

include hAdj in
theorem originalU06RawSlabMomentBound851 {ρ:ℝ} (hρ:0≤ρ)
    (mom:∀ v:V,‖R v‖=1→∃ C:ℝ,0≤C∧∀ i:ℕ,
      (⟪R v,R (((B*A)^(2^i+2^i)) v)⟫_ℂ).re≤C*ρ^(4*2^i)) :
    ∀ v:V, ‖R (A v)‖≤ρ*‖R v‖ := by
  intro v
  let K:=originalU06RawSlabColumn851 R A B hAdj
  have hb := coreColumnReflectedMomentBound944 K hρ (by
    intro x hx
    obtain ⟨w,hw⟩:=x.property
    have ex:x=R.rangeRestrict w:=Subtype.ext hw.symm
    have hnorm:‖R w‖=1:=by rw [ex] at hx; exact hx
    obtain ⟨C,hC,hM⟩:=mom w hnorm
    refine ⟨C,hC,fun i=>?_⟩
    rw [ex]
    change (⟪R w, (((coreColumnGram944 (originalU06RawSlabColumn851 R A B hAdj))^(2^i+2^i)) (R.rangeRestrict w):H)⟫_ℂ).re≤_
    rw [originalU06RawSlabGramPow_read851]
    exact hM i) (R.rangeRestrict v)
  change ‖((originalU06RawSlabColumn851 R A B hAdj).act (R.rangeRestrict v):H)‖≤_
    at hb
  rw [originalU06RawSlabColumn_read851] at hb
  exact hb

#print axioms originalU06RawSlabGram_read851
#print axioms originalU06RawSlabGramPow_read851
#print axioms originalU06RawSlabMomentBound851
end
end XuGap.NativeSchwartz

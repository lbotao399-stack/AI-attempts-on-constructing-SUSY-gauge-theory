import XuGap.LiftVacuum
import XuGap.ContinuumSector

/-!
# Rotation commutes with the absolutely convergent vacuum column
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E j : ℝ} {R : Spatial ≃ₗᵢ[ℝ] Spatial} {g : L}
variable {ι : Type} [CompleteSpace H] {X : ContinuumSector S L ι} {i k : ι}
    {V : H →L[ℂ] H} {Ω : H} (p : LiftCuts V Ω) (f : TimeTest)
    {Y : ι → ℕ → H →L[ℂ] H} {m : ι → ℕ} {C : ι → ℝ}
    (a : ∀ i, LiftGrowth V (Y i) (m i) (C i)) (W : H →L[ℂ] H)
    (s : Finset ι) (c : ι → ℂ) (b : ι → ι)
    (hu : ∀ j t v, p.U j t (W v) = W (p.U j t v))
    (hp : ∀ j v, p.piece j (W v) = W (p.piece j v))
    (hy : ∀ j, W (Y i j Ω) = ∑ k ∈ s, c k • Y (b k) j Ω)

include hu hp hy in
theorem LiftCuts.rotate_block (j : ℕ) (t : ℝ) :
    W (p.block (Y i) j t Ω) = ∑ k ∈ s, c k • p.block (Y (b k)) j t Ω := by
  simp only [block,ContinuousLinearMap.mul_apply,p.fixed,p.vacuum,← hu,← hp,hy,map_sum,map_smul]

include hu hp hy in
theorem LiftCuts.rotate_part (j : ℕ) :
    W ((p.transfer (a i)).part f j 0 Ω) =
      ∑ k ∈ s, c k • (p.transfer (a (b k))).part f j 0 Ω := by
  have hi (k : ι) := (p.integrable (a k) f j).apply_continuousLinearMap Ω
  have he (k : ι) : (p.transfer (a k)).part f j 0 Ω =
      ∫ t, (f t • p.block (Y k) j t) Ω := by
    rw [p.term,ContinuousLinearMap.integral_apply (p.integrable (a k) f j)]
  simp_rw [he]
  rw [← W.integral_comp_comm (hi i)]
  simp_rw [← integral_smul]
  rw [← integral_finset_sum s (f := fun k t => c k • (f t • p.block (Y (b k)) j t) Ω)
    (fun k _ => (hi (b k)).smul (c k))]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ContinuousLinearMap.smul_apply,map_smul,p.rotate_block W s c b hu hp hy,Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

include hu hp hy in
theorem LiftCuts.rotate_column :
    W (p.column (a i) f Ω) = ∑ k ∈ s, c k • p.column (a (b k)) f Ω := by
  have ha (l : ι) : HasSum (fun j => (p.transfer (a l)).part f j 0 Ω) (p.column (a l) f Ω) :=
    (ContinuousLinearMap.apply ℂ H Ω).hasSum ((p.transfer (a l)).summable f 0).hasSum
  have h := W.hasSum (ha i)
  simp_rw [p.rotate_part f a W s c b hu hp hy] at h
  exact h.unique (hasSum_sum (fun k _ => (ha (b k)).const_smul (c k)))

#print axioms XuGap.LiftCuts.rotate_block
#print axioms XuGap.LiftCuts.rotate_part
#print axioms XuGap.LiftCuts.rotate_column

end XuGap

import ObserverMean

/-! Match the exact uncut observer frame to the whole-height projectors
of the positive sea, including ties and the original kernel. -/

noncomputable section
open Finset Module XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
open XuGap.ActualD01SpectralProjection XuGap.ActualU1PolaritySpectralU01
open scoped Matrix
namespace XuGap.ObserverRank
set_option maxHeartbeats 2000000

variable {n : ℕ} [NeZero n] (U : Config n) (q τ : ℝ)

def middle := (heights U).filter (fun c => q ≤ c^2 ∧ c^2 < τ)

theorem matrix_cut :
    (∑ c ∈ middle U q τ, heightProjection U c) =
      energyMask U (fun r => decide (q ≤ r ∧ r < τ)) := by
  change (∑ c ∈ middle U q τ, specLinear (energyFrame U)
      (fun i => if decide (energyEigen U i = c^2) then 1 else 0)) =
    specLinear (energyFrame U) (fun i =>
        if decide (q ≤ energyEigen U i ∧ energyEigen U i < τ) then 1 else 0)
  rw [← map_sum]
  apply congrArg
  funext i
  simp only [sum_apply,decide_eq_true_eq]
  split
  next h =>
    let c := Real.sqrt (energyEigen U i)
    have hc : c ∈ heights U := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have h0 : 0 ≤ c := Real.sqrt_nonneg _
    have he : c^2 = energyEigen U i := Real.sq_sqrt (energy_eigen_nonnegative U i)
    have hm : c ∈ middle U q τ := mem_filter.mpr ⟨hc,by rwa [he]⟩
    rw [sum_eq_single_of_mem c hm]
    · rw [if_pos he.symm]
    · intro b hb hbc
      have h1 := heights_nonneg U (mem_filter.mp hb).1
      exact if_neg (by intro eq; apply hbc; nlinarith)
  next h =>
    apply sum_eq_zero
    intro c hc
    apply if_neg
    intro he
    exact h (he.symm ▸ (mem_filter.mp hc).2)

theorem native_cut :
    band U q τ =
      Matrix.toEuclideanLin (∑ c ∈ middle U q τ, heightProjection U c) := by
  rw [matrix_cut]
  apply (basis U).toBasis.ext
  intro i
  change band U q τ (basis U i) =
    Matrix.toEuclideanLin (energyMask U _) (basis U i)
  have h : (star (energyFrame U)) *ᵥ ⇑(basis U i) = Pi.single i 1 :=
    (energy_positive U).1.star_eigenvectorUnitary_mulVec i
  have g : energyFrame U *ᵥ Pi.single i 1 = ⇑(basis U i) :=
    (energy_positive U).1.eigenvectorUnitary_mulVec i
  have hmask : (energyMask U (fun r => decide (q ≤ r ∧ r < τ))) *ᵥ ⇑(basis U i) =
      if q ≤ energy U i ∧ energy U i < τ then ⇑(basis U i) else 0 := by
    unfold energyMask spec
    rw [← Matrix.mulVec_mulVec,h,← Matrix.mulVec_mulVec,Matrix.diagonal_mulVec_single]
    change _ = if q ≤ energyEigen U i ∧ energyEigen U i < τ then _ else _
    simp only [decide_eq_true_eq]
    split <;> simp [g]
  apply PiLp.ext
  intro j
  change (band U q τ (basis U i)) j = ((energyMask U _) *ᵥ ⇑(basis U i)) j
  rw [hmask]
  simp only [band,LinearMap.sub_apply,LinearMap.comp_apply,mask,regular_basis]
  by_cases hl : q ≤ energy U i <;> by_cases hh : τ ≤ energy U i <;>
    simp [hl,hh,regular_basis,not_lt.mpr,lt_of_not_ge]

variable {ι : Type*} [Fintype ι] (m : ℝ) (v w : ι → Slot n → ℂ)

def tests := Matrix.toEuclideanLin (Matrix.of v)
def propagators (j : ι) : Fine n :=
  (WithLp.equiv 2 _).symm (((massive U m)⁻¹ * (-charge)) *ᵥ w j)

theorem native_full (i j : ι) :
    columns (tests v) (propagators U m w) j i = rawPair U m (v i) (w j) := by
  change v i ⬝ᵥ (((massive U m)⁻¹ * (-charge)) *ᵥ w j) = _
  rw [Matrix.dotProduct_mulVec,rawPair]

theorem native_middle (i j : ι) :
    restricted U q τ (tests v) (propagators U m w) j i =
      ∑ c ∈ middle U q τ, binPair U m c (v i) (w j) := by
  unfold restricted columns
  rw [native_cut]
  change v i ⬝ᵥ ((∑ c ∈ middle U q τ, heightProjection U c) *ᵥ
    (((massive U m)⁻¹ * (-charge)) *ᵥ w j)) = _
  rw [Matrix.dotProduct_mulVec,Matrix.dotProduct_mulVec]
  change rawPair U m (v i ᵥ* ∑ c ∈ middle U q τ, heightProjection U c) (w j) = _
  generalize middle U q τ = s
  induction s using Finset.induction_on with
  | empty => simp [rawPair]
  | @insert c s hc ih =>
    rw [sum_insert hc,sum_insert hc,← ih,Matrix.vecMul_add]
    simp only [binPair,rawPair,Matrix.add_vecMul,add_dotProduct]

#print axioms XuGap.ObserverRank.matrix_cut
#print axioms XuGap.ObserverRank.native_cut
#print axioms XuGap.ObserverRank.native_full
#print axioms XuGap.ObserverRank.native_middle

end XuGap.ObserverRank

import XuGap.ParallelSpinor

/-!
# Exact kernel at flat links

If all plaquettes are trivial, the Wilson modulus dominates identity.
The real part of the Wilson form then forces every term of the
covariant difference energy of an overlap zero mode to vanish.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
namespace XuGap

variable {S : Type*} [Fintype S] [DecidableEq S] (F : SpinTransport S)

local notation "opS" => (toEuclideanCLM (𝕜 := ℂ) (n := S))

theorem SpinTransport.zero_realForm (v : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 ≤ r ^ 2)
    (hz : opS F.halfOverlap v = 0) :
    realForm v F.negativeWilson ≤ -(‖v‖ ^ 2) := by
  have hgap : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 / 2 ≤ r ^ 2 :=
    fun {_} hr => le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) (h hr)
  rw [SpinTransport.halfOverlap, ← Complex.coe_smul (1/2 : ℝ), map_smul,
    ContinuousLinearMap.smul_apply, smul_eq_zero] at hz
  have hm := hz.resolve_left (by norm_num)
  rw [map_add, map_one, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] at hm
  have he : opS F.polarStep v = -v := eq_neg_of_add_eq_zero_right hm
  have he' : opS (star F.polarStep) v = -v := by
    have ht := unitary.star_mul_self_of_mem (F.polar_unitary hgap)
    calc
      _ = -(opS (star F.polarStep) (opS F.polarStep v)) := by rw [he, map_neg, neg_neg]
      _ = _ := by rw [← ContinuousLinearMap.mul_apply, ← map_mul, ht, map_one,
        ContinuousLinearMap.one_apply]
  rw [F.polar_factor hgap, realForm, map_mul, ContinuousLinearMap.mul_apply]
  have hh := realForm_star_right v (opS (cfc (abs : ℝ → ℝ) F.kernel) v) (star F.polarStep)
  rw [star_star, he', inner_neg_left, Complex.neg_re] at hh
  rw [hh]
  exact neg_le_neg (absolute_realForm_lower F.kernel_star h v)

theorem SpinTransport.zero_energy (v : SpinSpace S)
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 ≤ r ^ 2)
    (hz : opS F.halfOverlap v = 0) (i : Fin 4) : opS (1 - F.step i) v = 0 := by
  have hb := F.zero_realForm v h hz
  have hn : realForm v (-1) = -(‖v‖^2) := by
    rw [realForm, map_neg, map_one, ContinuousLinearMap.neg_apply, ContinuousLinearMap.one_apply,
      inner_neg_right, Complex.neg_re]
    exact congrArg Neg.neg (inner_self_eq_norm_sq (𝕜 := ℂ) v)
  simp only [SpinTransport.negativeWilson, Fin.sum_univ_four, realForm_add, hn,
    F.real_direction, F.real_second] at hb
  by_contra hi
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hi)
  have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  rcases cases4 i with rfl|rfl|rfl|rfl <;> linarith only [hb, hp, sq_nonneg ‖opS (1 - F.step 0) v‖,
    sq_nonneg ‖opS (1 - F.step 1) v‖, sq_nonneg ‖opS (1 - F.step 2) v‖,
    sq_nonneg ‖opS (1 - F.step 3) v‖]

theorem SpinTransport.zero_iff_parallel
    (h : ∀ {r : ℝ}, r ∈ spectrum ℝ F.kernel → 1 ≤ r ^ 2) (v : S → ℂ) :
    F.halfOverlap *ᵥ v = 0 ↔ F.parallelSpinor v := by
  refine ⟨?_, F.parallel_zero (fun {_} hr => (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (h hr))⟩
  intro hz i
  let w : SpinSpace S := (EuclideanSpace.equiv _ ℂ).symm v
  have hw : opS F.halfOverlap w = 0 := congrArg (EuclideanSpace.equiv S ℂ).symm hz
  have ht : (1 - F.step i) *ᵥ v = 0 :=
    congrArg (EuclideanSpace.equiv S ℂ) (F.zero_energy w h hw i)
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at ht
  exact ht.symm

variable {n : ℕ} [NeZero n] {U : BoxGauge n}

def flatLinks (U : BoxGauge n) : Prop :=
  ∀ (x : BoxSite n) (i j : Fin 4), i ≠ j → squarePath U x i j = 1

theorem flatLinks_density (h : flatLinks U) (β : ℝ) : 0 < gaugeDensity β U := by
  apply Finset.prod_pos
  intro p _
  rw [h _ _ _ p.2.2.ne]
  exact faceWeight_one_pos _

theorem flatLinks_gap (h : flatLinks U) {r : ℝ}
    (hr : r ∈ spectrum ℝ (physicalFrame U).kernel) : 1 ≤ r ^ 2 := by
  have hc (i j : Fin 4) (hn : i ≠ j) :
      exchangeBound ((physicalFrame U).step i) ((physicalFrame U).step j) 0 := by
    apply (fullShift_exchange U i j).trans
    rw [adjShift_square U hn]
    simp only [adjFace, h _ _ _ hn, adjColor_one, edgeMatrix_id, one_mul, sub_self, norm_zero]
    exact le_rfl
  simpa only [mul_zero, sub_zero] using (physicalFrame U).kernel_spectral hc hr

theorem flatLinks_kernel (h : flatLinks U) (v : FullSlot n → ℂ) :
    physicalOverlap U *ᵥ v = 0 ↔ ∀ i, fullShift U i *ᵥ v = v :=
  (physicalFrame U).zero_iff_parallel (flatLinks_gap h) v

end XuGap

#print axioms XuGap.SpinTransport.zero_realForm
#print axioms XuGap.SpinTransport.zero_energy
#print axioms XuGap.SpinTransport.zero_iff_parallel
#print axioms XuGap.flatLinks_density
#print axioms XuGap.flatLinks_gap
#print axioms XuGap.flatLinks_kernel

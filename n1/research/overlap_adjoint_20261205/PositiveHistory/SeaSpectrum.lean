import SeaRecursion
import XuGap.ActualD01SpectralProjection

/-! Use the native overlap singular projectors without deleting zero.
The positive sea moves the heights and keeps the entire eigenspaces. -/

noncomputable section
open scoped Matrix
open Finset XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU2GWAlgebra XuGap.ActualU1PolaritySpectralU01
namespace XuGap.PositiveHistory
set_option maxHeartbeats 1000000

variable {n : ℕ} [NeZero n]

def heights (U : Config n) : Finset ℝ :=
  univ.image (fun i : Slot n => Real.sqrt (energyEigen U i))

theorem heights_nonneg (U : Config n) {c : ℝ} (h : c ∈ heights U) : 0 ≤ c := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact Real.sqrt_nonneg _

theorem all_projectors (U : Config n) :
    ∑ c ∈ heights U, heightProjection U c = 1 := by
  let V := energyFrame U
  change (∑ c ∈ heights U, specLinear V
    (fun i => if decide (energyEigen U i = c^2) then 1 else 0)) = 1
  rw [← map_sum]
  refine Eq.trans (congrArg (specLinear V) ?_) (spec_one V (energyFrame_unitary_right U))
  funext i
  simp only [sum_apply,decide_eq_true_eq,Pi.one_apply]
  let c := Real.sqrt (energyEigen U i)
  have hc : c ∈ heights U := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  have h0 : 0 ≤ c := Real.sqrt_nonneg _
  have he : c^2 = energyEigen U i := Real.sq_sqrt (energy_eigen_nonnegative U i)
  rw [sum_eq_single_of_mem c hc]
  · rw [if_pos he.symm]
  · intro b hb hbc
    have h1 := heights_nonneg U hb
    exact if_neg (by intro eq; apply hbc; nlinarith)

theorem projector_disjoint (U : Config n) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hne : b ≠ c) :
    heightProjection U b * heightProjection U c = 0 := by
  have h : b^2 ≠ c^2 := by intro e; apply hne; nlinarith
  unfold heightProjection energyMask
  rw [spec_mul _ (energyFrame_unitary_left U)]
  refine Eq.trans (congrArg (specLinear (energyFrame U)) ?_) (map_zero _)
  funext i
  by_cases ha : energyEigen U i = b^2
  · simp [ha,h]
  · simp [ha]

theorem mass_square (β m : ℝ) (U : Config n) (ha : gaugeDensity β U ≠ 0) :
    star (massive U m) * massive U m =
      ((m^2 : ℝ) : ℂ) • (1 : Op n) + ((1-m^2 : ℝ) : ℂ) • inverseEnergy U := by
  have h := actual_overlap_circle β U ha
  unfold massive inverseEnergy
  rw [star_add,star_smul,star_smul,star_one,show star (m:ℂ)=(m:ℂ) by simp,
    show star ((1-m:ℝ):ℂ)=((1-m:ℝ):ℂ) by simp]
  simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,one_mul,mul_one,h]
  push_cast
  module

theorem massive_height (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (c : ℝ) :
    star (massive U m) * massive U m * heightProjection U c =
      ((c^2 + m^2 * (1-c^2) : ℝ) : ℂ) • heightProjection U c := by
  rw [mass_square β m U ha,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,
    height_energy,smul_smul,← add_smul]
  congr 1
  push_cast
  ring

theorem distinct_heights (m b c : ℝ) (hm : 0 < m) (hm' : m < 1)
    (hb : 0 ≤ b) (hbc : b < c) :
    b^2 + m^2 * (1-b^2) < c^2 + m^2 * (1-c^2) := by
  have h1 : 0 < 1-m^2 := by nlinarith
  have h2 : 0 < c^2-b^2 := by nlinarith
  nlinarith [mul_pos h1 h2]

theorem inverse_split (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m) :
    (massive U m)⁻¹ = 1 + ((1-m : ℝ) : ℂ) • ((1-overlap U) * (massive U m)⁻¹) := by
  have h := (inverse_two_sided _ (massive_unit β U m ha hm)).2
  have e : ((1-m : ℝ) : ℂ) • (1-overlap U) = 1-massive U m := by
    unfold massive
    push_cast
    module
  rw [← smul_mul_assoc,e,sub_mul,one_mul,h]
  abel

def binPair (U : Config n) (m c : ℝ) (v u : Slot n → ℂ) : ℂ :=
  rawPair U m (v ᵥ* heightProjection U c) u

theorem sum_bins (U : Config n) (m : ℝ) (v u : Slot n → ℂ) :
    rawPair U m v u = ∑ c ∈ heights U, binPair U m c v u := by
  have h (s : Finset ℝ) :
      (∑ c ∈ s, binPair U m c v u) =
        rawPair U m (v ᵥ* ∑ c ∈ s, heightProjection U c) u := by
    induction s using Finset.induction_on with
    | empty => simp [rawPair]
    | @insert c s hc ih =>
      rw [sum_insert hc,sum_insert hc,ih,Matrix.vecMul_add]
      simp only [binPair,rawPair,Matrix.add_vecMul,add_dotProduct]
  rw [h,all_projectors,Matrix.vecMul_one]

/-- Every independent bin assignment is summed on the actual regulator.
The zero eigenspace of the massless overlap is present whenever nonempty. -/
theorem native_assignments (β m : ℝ) (U : Config n)
    (ha : gaugeDensity β U ≠ 0) (hm : 0 < m)
    (d : ℕ) (z : Fin (2*d) → Slot n → ℂ) :
    fieldWord U m (2*d) z =
      (∑ p ∈ plans d, ∑ h ∈ Fintype.piFinset (fun _ : Fin d => heights U),
        ∏ i, entries d p id (fun v u => binPair U m (h i) (z v) (z u)) i) *
      vacuum U m :=
  actual_resolved_word β m U ha hm z d id (heights U)
    (fun c v u => binPair U m c (z v) (z u)) (fun v u => sum_bins U m (z v) (z u))

#print axioms XuGap.PositiveHistory.heights_nonneg
#print axioms XuGap.PositiveHistory.all_projectors
#print axioms XuGap.PositiveHistory.projector_disjoint
#print axioms XuGap.PositiveHistory.mass_square
#print axioms XuGap.PositiveHistory.massive_height
#print axioms XuGap.PositiveHistory.distinct_heights
#print axioms XuGap.PositiveHistory.inverse_split
#print axioms XuGap.PositiveHistory.sum_bins
#print axioms XuGap.PositiveHistory.native_assignments

end XuGap.PositiveHistory

import XuGap.BallBand

/-!
# A fixed partition away from zero using four Hermitian squares
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

def fourSpinors : Fin 4 → ℂ := ![0,1,-1,Complex.I]

theorem fourSpinors_norm (i : Fin 4) : ‖fourSpinors i‖ ≤ 1 := by
  fin_cases i <;> simp [fourSpinors]

theorem fourSpinors_span (k : Momentum) (hk : k ≠ 0) :
    ∃ i : Fin 4, ⟪k,(2:ℝ) • nullChart (fourSpinors i)⟫_ℝ ≠ 0 := by
  by_contra! h
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  rw [show fourSpinors 2 = -1 from rfl] at c
  rw [show fourSpinors 3 = Complex.I from rfl] at d
  simp only [real_inner_smul_right,nullChart_pair,Complex.normSq_apply] at a b c d
  norm_num [fourSpinors] at a b c d
  apply hk
  ext i
  rw [PiLp.zero_apply]
  fin_cases i
  · change k 0 = 0
    linarith
  · change k 1 = 0
    linarith
  · change k 2 = 0
    linarith
  · change k 3 = 0
    linarith

structure BallPartition where
  count : ℕ
  patch : Fin count → CompactTransfer
  spin : Fin count → Fin 4
  divide : Fin count → 𝓢(Momentum, ℂ)
  sum : ∀ k, ∑ i, (patch i).f k = centerRing.f k
  product : ∀ i k, divide i k * (⟪k,(2:ℝ) • nullChart (fourSpinors (spin i))⟫_ℝ : ℂ) =
    (patch i).test k
  support : ∀ i k, divide i k ≠ 0 → ‖k‖ ≤ 8

theorem ball_partition : Nonempty BallPartition := by
  let W := fun i => {k : Momentum | ⟪k,(2:ℝ) • nullChart (fourSpinors i)⟫_ℝ ≠ 0}
  have ho (i) : IsOpen (W i) := isOpen_ne_fun (by fun_prop) continuous_const
  have hu : tsupport centerRing.f ⊆ ⋃ i, W i := fun k hk =>
    Set.mem_iUnion.mpr (fourSpinors_span k (fun e => centerRing_zero (e ▸ hk)))
  obtain ⟨n,g,z,h,hs⟩ := smooth_subdivision centerRing W ho hu
  choose d hd he using fun i => patch_divide (g i) ((2:ℝ) • nullChart (fourSpinors (z i)))
    (fun _ hk => (h i hk).2)
  refine ⟨⟨n,g,z,d,hs,hd,fun i k hk => ?_⟩⟩
  have ht : k ∈ tsupport centerRing.f :=
    (h i (subset_tsupport (g i).f (he i k hk))).1
  have hh : tsupport centerRing.f ⊆ {y : Momentum | ‖y‖ ≤ 8} :=
    closure_minimal (fun _ hy => centerRing_bound hy) (isClosed_le continuous_norm continuous_const)
  exact hh ht

def BallPartition.cost (u : BallPartition) (R : ℝ) (f : ContDiffBump (0:ℝ)) :=
  ∑ i, 16 * oddPatchCost (u.divide i) (ballConstant R f) 8

theorem BallPartition.nonneg (u : BallPartition) (R : ℝ) (f : ContDiffBump (0:ℝ)) :
    0 ≤ u.cost R f := by
  apply Finset.sum_nonneg
  intro i _
  have h := shellCost_nonneg (u.divide i)
  unfold oddPatchCost ballConstant oddConstant
  positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ} {r : EnergyCut (G.P 0) P} {he : 0 < e}
    [CompleteSpace H] {R : ℝ} {f : ContDiffBump (0 : ℝ)}
    (a : BallFamily G Γ f R) {U : Momentum → H →L[ℂ] H} {w : ℂ}

theorem BallFamily.annular (u : BallPartition) (hu : e ≤ 1)
    (h : a.realizes r he U w) (b : BallBand G r he U) {τ : ℝ} (ht : 0 < τ) :
    ‖shellRead centerRing.test τ U‖ ≤ u.cost R f * e * √(τ/e) := by
  rw [shellRead_pieces b.regular τ centerRing u.patch u.sum,BallPartition.cost,
    Finset.sum_mul,Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    a.patch hu (fourSpinors_norm (u.spin i)) h b ht (u.support i) (u.product i))

#print axioms XuGap.fourSpinors_norm
#print axioms XuGap.fourSpinors_span
#print axioms XuGap.ball_partition
#print axioms XuGap.BallPartition.nonneg
#print axioms XuGap.BallFamily.annular

end XuGap

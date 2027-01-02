import PairedCells.Squares

/-! The total absolute variation over spectral assignments costs one pairing count. Each transformed test vector enters with its original Euclidean norm. -/
namespace XuGap.PairedCells
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
variable [Fintype ι] {k : ℕ} (F : Fin k → Slot n → ℂ)
variable (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r

omit [Fintype ι] in
theorem change (c : ι) : cell U κ c * T = T * cell U κ c := by
  rw [diagonal,ModeProduct.diagonal,PowerTrace.mul,PowerTrace.mul]
  congr 1
  funext i
  exact mul_comm _ _

include g even hr in
theorem variation :
    (∑ f, ‖component U κ F f‖) ≤ ModeProduct.product D r *
      (count k * ∏ i, length (F i ᵥ* T)) := by
  let w (i : Fin k) (c : ι) := length ((F i ᵥ* T) ᵥ* cell U κ c)
  refine estimate w (fun _ _ => OrderedBound.positive _)
    (fun i => length (F i ᵥ* T)) (fun _ => (euclidean U κ _).le) _
    (ModeProduct.product_nonneg _ _) _ (fun f => selection β U g even κ F f) ?_
  intro f
  unfold component w
  have b := ModeProduct.word β U g r hr (fun i => F i ᵥ* cell U κ (f i))
  simp only [vecMul_vecMul,change] at b ⊢
  exact b

variable (s : Finset (Fin k)) (B : Fin k → ℝ)
    (bound : ∀ z : ℝ, 0 < z → ∀ i, length (F i ᵥ* ModeProduct.changeBasis (overlap U) z)
      ≤ (ite (i ∈ s) z⁻¹ 1) * B i)

include g even bound in
theorem optimized :
    (∑ f, ‖component U κ F f‖) ≤ ModeProduct.leading D s.card *
      (count k * ∏ i, B i) := by
  have pos (i : Fin k) : 0 ≤ B i := by
    simpa using (OrderedBound.positive _).trans (bound 1 zero_lt_one i)
  apply ModeProduct.optimize _ _ (mul_nonneg (count_nonneg _) (Finset.prod_nonneg (fun i _ => pos i)))
  intro y hy
  rw [div_eq_mul_inv,mul_assoc,mul_left_comm _ (count k),← ModeProduct.costs_product y s B]
  exact (variation β U g even κ F y hy).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => OrderedBound.positive _)
      (fun i _ => bound y hy i)) (count_nonneg _)) (ModeProduct.product_nonneg _ _))

end

/-! Unrestricted and equation positions may be interleaved. Joint weights may couple all labels and have arbitrary phases. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (even : Even n)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι)
open OrderedBound (length)
variable [Fintype ι] {k : ℕ} (F : Fin k → Slot n → ℂ)
variable (r : ℝ) (hr : 0 < r)
local notation "T" => ModeProduct.changeBasis (overlap U) r

variable (s : Finset (Fin k)) (B : Fin k → ℝ)
    (b : ∀ i ∈ s, length (F i) ≤ B i)
    (e : ∀ i ∉ s, ∃ f : Slot n → ℂ, F i = f ᵥ* overlap U ∧ length f ≤ B i)

theorem reweight (z : (Fin k → ι) → ℂ) (h : ∀ f, ‖z f‖ ≤ 1) :
    ‖∑ f, z f * component U κ F f‖ ≤ ∑ f, ‖component U κ F f‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun f _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (h f)

include g even b e

theorem mixed :
    (∑ f, ‖component U κ F f‖) ≤ ModeProduct.leading D s.card *
      (count k * ∏ i, B i) := by
  apply optimized β U g even κ F s B
  intro y hy i
  by_cases d : i ∈ s
  · rw [if_pos d]
    exact (OrderedBound.right _ _).trans (mul_le_mul (ModeProduct.cost _ _ hy) (b _ d)
      (OrderedBound.positive _) (by positivity))
  obtain ⟨f,t,c⟩ := e i d
  rw [if_neg d,one_mul,t,vecMul_vecMul]
  exact (OrderedBound.right _ _).trans ((mul_le_of_le_one_left (OrderedBound.positive _)
    (ModeProduct.derivative_norm _ _ hy (ModeProduct.dirac U))).trans c)

theorem null (a : s.card < (Finset.univ.filter (fun i => ModeProduct.spectrum D i = 0)).card)
    (f : Fin k → ι) : component U κ F f = 0 := by
  have z := mixed β U g even κ F s B b e
  rw [ModeProduct.vanish D s.card a,zero_mul] at z
  exact norm_le_zero_iff.mp ((Finset.single_le_sum (f:=fun j => ‖component U κ F j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ f)).trans z)

end

end
end XuGap.PairedCells
#print axioms XuGap.PairedCells.change
#print axioms XuGap.PairedCells.variation
#print axioms XuGap.PairedCells.optimized
#print axioms XuGap.PairedCells.reweight
#print axioms XuGap.PairedCells.mixed
#print axioms XuGap.PairedCells.null

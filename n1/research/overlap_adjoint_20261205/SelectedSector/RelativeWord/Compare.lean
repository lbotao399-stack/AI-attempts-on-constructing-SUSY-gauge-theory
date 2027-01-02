import RelativeWord.Congruent

/-! Eliminate the basis determinant using the exact massive vacuum at the same gauge configuration. -/
namespace XuGap.RelativeWord
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z
open OrderedBound Matrix
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    (lo : 2 ≤ n) (even : Even n)

include g hm u even in
theorem cancel :
    (orderedMatrix T).det * vacuum U m = 1 := by
  have p := pf_congr_even (slotCount_even n) (orderedMatrix (majoranaMatrix U m))
    (orderedMatrix T)
  rw [← ordered_transpose,← ordered_mul,← ordered_mul,massive_form β U g m hm u,
    orientation n even] at p
  exact p.symm

omit [NeZero n] in
theorem rotated (v : Slot n → ℂ) (A : Op n) :
    length ((fun i => v ((slotOrder n).symm i)) ᵥ* orderedMatrix A) =
      length (v ᵥ* A) := by
  rw [← relabel (v ᵥ* A)]
  congr 1
  funext i
  exact (slotOrder n).symm.sum_comp (fun j => v j * A j ((slotOrder n).symm i))

include g hm u even lo in
theorem value : ‖vacuum U m‖ = (vacuum U m).re := by
  have h := actual_pointwise_massive_positive ⟨n,lo,even⟩ β U g m hm u
  have e : vacuum U m = ((vacuum U m).re : ℂ) :=
    Complex.ext rfl (vacuum_im_zero β U g m)
  exact (congrArg norm e).trans ((Complex.norm_real _).trans (Real.norm_of_nonneg h.le))

end

/-! All ordered massless words admit a pointwise comparison with the massive vacuum at the same field. No inverse of the massless matrix occurs. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew
open ActualU2PfaffianBinomial ActualU2VacuumSign ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
local notation "Z" => ((1-m:ℝ):ℂ) • (1-D)
local notation "T" => binMatrix Z
open OrderedBound Matrix
variable {k : ℕ} (F : Fin k → Slot n → ℂ)
    (lo : 2 ≤ n) (even : Even n)

theorem all_degrees {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ)
    (f : Fin k → Fin N → ℂ) :
    orderedWord N k (Bᵀ*A*B) (rotate f B) = B.det * orderedWord N k A f := by
  by_cases h : k ≤ N ∧ (N-k)%2=0
  · exact congruence (r:=(N-k)/2) (by omega) A f B
  by_cases e : N=0
  · have a : k≠0 := by omega
    simp [orderedWord,e,a]
  simp [orderedWord,e,h]

theorem transformed_norm (A B : Op n) (a : ‖Bᵀ*A*B‖ ≤ 1) :
    ‖(orderedMatrix B)ᵀ * orderedMatrix A * orderedMatrix B‖ ≤ 1 := by
  have b := compress (Bᵀ*A*B) (slotOrder n).symm (slotOrder n).symm.injective a
  change ‖orderedMatrix (Bᵀ*A*B)‖ ≤ 1 at b
  rw [ordered_mul,ordered_mul,ordered_transpose] at b
  exact b

theorem transported (A B : Op n) (z : ℂ)
    (a : ‖Bᵀ*A*B‖ ≤ 1) (c : (orderedMatrix B).det * z = 1) :
    ‖orderedWord (slotCount n) k (orderedMatrix A)
      (fun j i => F j ((slotOrder n).symm i))‖ ≤ ‖z‖ * ∏ j, length (F j ᵥ* B) := by
  let f := fun j i => F j ((slotOrder n).symm i)
  have e : orderedWord (slotCount n) k (orderedMatrix A) f =
      z * orderedWord (slotCount n) k ((orderedMatrix B)ᵀ * orderedMatrix A * orderedMatrix B)
        (rotate f (orderedMatrix B)) := by
    rw [all_degrees,← mul_assoc,mul_comm z,c,one_mul]
  rw [e,norm_mul]
  exact mul_le_mul_of_nonneg_left ((bound _ _ (transformed_norm A B a)).trans_eq
    (Finset.prod_congr rfl fun i _ => rotated (F i) B)) (norm_nonneg _)

include g hm u even lo in
theorem compare :
    ‖fieldWord U masslessTuning k F‖ ≤
      (vacuum U m).re * ∏ j, length (F j ᵥ* T) := by
  rw [← value β U g m hm u lo even]
  exact transported F _ _ _ (massless_form β U g m hm u) (cancel β U g m hm u even)

end

end
end XuGap.RelativeWord
#print axioms XuGap.RelativeWord.cancel
#print axioms XuGap.RelativeWord.rotated
#print axioms XuGap.RelativeWord.value
#print axioms XuGap.RelativeWord.all_degrees
#print axioms XuGap.RelativeWord.transformed_norm
#print axioms XuGap.RelativeWord.transported
#print axioms XuGap.RelativeWord.compare

import ExactContacts.Leaves

/-!
# The clover component and the exact variance left over

The curvature is the U01 clover with generator -i σ/2. No generator
rescaling is made. Each single-face value below uses the same generator,
so its arithmetic mean is exactly the curvature coordinate.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
  XuGap.ActualU1GaugeAdmissionU01
namespace ExactContacts

def leafCoord (A : Mat2) (i : Fin 3) : ℝ :=
  -traceReal (physicalGenerator i * (A - star A))

theorem leaf_square (u : SU2) :
    (∑ i, leafCoord (fundamental u) i ^ 2) = 4 - traceReal (fundamental u) ^ 2 := by
  let z := fundamental u 0 0
  let w := fundamental u 0 1
  have e : fundamental u = !![z,w;-star w,star z] := fundamental_form u
  have f := congrArg (fun A : Mat2 => (A 0 0).re) (fund_unitaryR u)
  rw [e] at f ⊢
  rw [Fin.sum_univ_three]
  simp only [leafCoord, physicalGenerator,
    show colorBasis 0 = !![0,Complex.I;Complex.I,0] from rfl,
    show colorBasis 1 = !![0,1;-1,0] from rfl,
    show colorBasis 2 = !![Complex.I,0;0,-Complex.I] from rfl]
  norm_num [traceReal, Matrix.trace,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.star_apply, Fin.sum_univ_two,
    Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
    Complex.sub_im, Complex.neg_re, Complex.neg_im,
    show (2:Fin 3)=Fin.succ (Fin.succ 0) from rfl] at f ⊢
  linear_combination (norm := ring) 4 * f

variable {n : ℕ} [NeZero n]

def leafVector (U : Config n) (x : Site n) (μ ν : Fin 4) (p : Fin 4) : Fin 3 → ℝ :=
  leafCoord (holonomy U x (cloverLeaves μ ν p))

theorem leaf_sum (U : Config n) (x : Site n) (μ ν : Fin 4) (i : Fin 3) :
    (∑ p, leafVector U x μ ν p i) = 4 * curvatureCoord U x μ ν i := by
  simp only [curvatureCoord, clover, leafVector, leafCoord, traceReal, mul_smul_comm,
    Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul, Complex.mul_re,
    Complex.re_sum, Finset.sum_neg_distrib]
  norm_num
  ring

theorem face_vectors (U : Config n) (x : Site n) (μ ν : Fin 4) :
    fourFaces U x μ ν = ∑ p, ∑ i, leafVector U x μ ν p i ^ 2 := by
  rw [← face_sum]
  apply Finset.sum_congr rfl
  intro p _
  obtain ⟨u,h⟩ := based_holonomy U x (cloverLeaves μ ν p)
  simp only [leafVector, h, leaf_square]

/-- The sum of the squared deviations of the four actual transported leaves. -/
def scatter (U : Config n) (x : Site n) (μ ν : Fin 4) : ℝ :=
  ∑ p, ∑ i, (leafVector U x μ ν p i - curvatureCoord U x μ ν i) ^ 2

theorem scatter_nonneg (U : Config n) (x : Site n) (μ ν : Fin 4) :
    0 ≤ scatter U x μ ν := by
  unfold scatter
  positivity

theorem scatter_zero (U : Config n) (x : Site n) (μ ν : Fin 4) :
    scatter U x μ ν = 0 ↔ ∀ p i, leafVector U x μ ν p i = curvatureCoord U x μ ν i := by
  unfold scatter
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), sq_eq_zero_iff,
    sub_eq_zero, Finset.mem_univ, forall_const]

theorem four_decomposition (U : Config n) (x : Site n) (μ ν : Fin 4) :
    fourFaces U x μ ν = 4 * (∑ i, curvatureCoord U x μ ν i ^ 2) + scatter U x μ ν := by
  rw [face_vectors, scatter, Finset.sum_comm,
    Finset.sum_comm (f := fun p i => (leafVector U x μ ν p i - curvatureCoord U x μ ν i) ^ 2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, leaf_sum]
  norm_num
  ring

theorem clover_loss (hn : 4 ≤ n) (U : Config n) (x : Site n) (α : Fin 4)
    {μ ν : Fin 4} (d : μ ≠ ν) :
    (∑ i : Fin 3, loss U μ ν (x,α,i)) =
      (∑ i, curvatureCoord U x μ ν i ^ 2) / 4 + scatter U x μ ν / 16 := by
  rw [local_loss hn U x α d, four_decomposition]
  ring

end ExactContacts

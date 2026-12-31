import SectorGap.QuarticTrace

/-! # Gauge rotation of a one-site row -/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap
open scoped Matrix
namespace SectorGap.LocalOrder.Quartic

abbrev Vector := Fin 3 → ℂ

def coord (i : Fin 3) : Vector := Pi.single i 1
def rotated (u : SU2) (i : Fin 3) : Vector := fun a => (adjColor u i a : ℂ)

def field (i : Fin 4) (v : Vector) : Raw :=
  ∑ a, v a • FreeAlgebra.ι ℂ (factor (i,a))

def contraction (i j : Fin 4) (v w : Vector) : ℂ :=
  (∑ a, v a * w a) * chargeSpin i j

theorem field_coord (i : Fin 4) (a : Fin 3) :
    field i (coord a) = FreeAlgebra.ι ℂ (factor (i,a)) := by
  simp [field,coord,Pi.single_apply,ite_smul]

theorem field_turn (u : SU2) (p : Index) :
    turn u (FreeAlgebra.ι ℂ (factor p)) = field p.1 (rotated u p.2) := by
  rw [turn,FreeAlgebra.lift_ι_apply]
  rfl

theorem contraction_coord (i j : Fin 4) (a b : Fin 3) :
    contraction i j (coord a) (coord b) = link (i,a) (j,b) := by
  simp [contraction,coord,Pi.single_apply,ite_mul,link,eq_comm]

theorem orthogonal (u : SU2) (a b : Fin 3) :
    ∑ c, rotated u a c * rotated u b c = if a = b then 1 else 0 := by
  let g : Matrix (Fin 3) (Fin 3) ℂ := fun i j => rotated u i j
  have h : gᵀ * g = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    have v := congrArg (fun x : ℝ => (x : ℂ)) (adj_orthogonal u i j)
    simpa only [Matrix.transpose_apply,g,rotated,Complex.ofReal_sum,Complex.ofReal_mul,
      apply_ite Complex.ofReal,Complex.ofReal_zero,Complex.ofReal_one] using v
  have k := congrFun (congrFun (Matrix.mul_eq_one_comm.mp h) a) b
  rw [Matrix.mul_apply,Matrix.one_apply] at k
  exact k

theorem contraction_turn (u : SU2) (p q : Index) :
    contraction p.1 q.1 (rotated u p.2) (rotated u q.2) = link p q := by
  simp [contraction,orthogonal,link,ite_mul]

theorem field_add (i : Fin 4) (v w : Vector) :
    field i (v+w) = field i v + field i w := by
  simp only [field,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem field_smul (i : Fin 4) (c : ℂ) (v : Vector) :
    field i (c • v) = c • field i v := by
  simp only [field,Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]

theorem left_add (i j : Fin 4) (v w z : Vector) :
    contraction i j (v+w) z = contraction i j v z + contraction i j w z := by
  simp only [contraction,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem right_add (i j : Fin 4) (v w z : Vector) :
    contraction i j v (w+z) = contraction i j v w + contraction i j v z := by
  simp only [contraction,Pi.add_apply,mul_add,Finset.sum_add_distrib,add_mul]

theorem left_smul (i j : Fin 4) (c : ℂ) (v w : Vector) :
    contraction i j (c • v) w = c * contraction i j v w := by
  simp only [contraction,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]

theorem right_smul (i j : Fin 4) (c : ℂ) (v w : Vector) :
    contraction i j v (c • w) = c * contraction i j v w := by
  simp only [contraction,Pi.smul_apply,smul_eq_mul,← mul_assoc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem by_coord (F : Vector → Raw)
    (add : ∀ v w, F (v+w) = F v + F w)
    (smul : ∀ c : ℂ, ∀ v, F (c • v) = c • F v)
    (zero : ∀ i, F (coord i) = 0) (v : Vector) : F v = 0 := by
  have h : (∑ i, (v i) • coord i) = v := by
    ext j
    simp [Finset.sum_apply,coord,Pi.single_apply]
  rw [← h,Fin.sum_univ_three,add,add,smul,smul,smul,zero,zero,zero]
  simp

end SectorGap.LocalOrder.Quartic

#print axioms SectorGap.LocalOrder.Quartic.field_coord
#print axioms SectorGap.LocalOrder.Quartic.field_turn
#print axioms SectorGap.LocalOrder.Quartic.contraction_coord
#print axioms SectorGap.LocalOrder.Quartic.orthogonal
#print axioms SectorGap.LocalOrder.Quartic.contraction_turn
#print axioms SectorGap.LocalOrder.Quartic.field_add
#print axioms SectorGap.LocalOrder.Quartic.field_smul
#print axioms SectorGap.LocalOrder.Quartic.left_add
#print axioms SectorGap.LocalOrder.Quartic.right_add
#print axioms SectorGap.LocalOrder.Quartic.left_smul
#print axioms SectorGap.LocalOrder.Quartic.right_smul
#print axioms SectorGap.LocalOrder.Quartic.by_coord

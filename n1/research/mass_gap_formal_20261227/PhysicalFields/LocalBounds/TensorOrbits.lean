import LocalBounds.DiagonalTurn
import LocalBounds.ExpCells
/-! A common field is polynomial in the matrix entries and
their conjugates. Only finite sums per field are assumed, with
neither a uniform degree nor finite dimension of the field space.
This is the tensor hypothesis of FiniteSpinOrbit in matrix coordinates. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : SL2 →* (V ≃ₗ[ℂ] V)}

abbrev Compose.entryIndex := Bool × Fin 2 × Fin 2

def Compose.slotEntry (g : SL2) (i : entryIndex) : ℂ :=
  let x := (g : Mat2) i.2.2 i.2.1
  if i.1 then conj x else x

def Compose.entryProduct (g : SL2) (w : List entryIndex) := (w.map (slotEntry g)).prod

def Compose.tensorOrbits (A : SL2 →* (V ≃ₗ[ℂ] V)) : Prop :=
  ∀ x : V, ∃ (n : ℕ) (w : Fin n → List entryIndex) (a : Fin n → V),
    ∀ g : SL2, A g x = ∑ i, entryProduct g (w i) • a i

def Compose.slotGrade (i : entryIndex) : ℝ := if i.2.1 = 0 then 1/2 else -(1/2)

theorem Compose.entry_diagonal (t : ℝ) (i : entryIndex) :
    slotEntry (diagonalRapidity t) i = (Real.exp (t * slotGrade i) : ℂ) * slotEntry 1 i := by
  rcases i with ⟨p,k,l⟩
  fin_cases k <;> fin_cases l <;>
    simp [slotEntry,slotGrade,diagonalRapidity,Matrix.one_apply,-Complex.ofReal_exp,
      div_eq_mul_inv,mul_neg]

theorem Compose.product_diagonal (t : ℝ) (w : List entryIndex) :
    entryProduct (diagonalRapidity t) w =
      (Real.exp (t * (w.map slotGrade).sum) : ℂ) * entryProduct 1 w := by
  induction w with
  | nil => simp [entryProduct]
  | cons i w ih =>
    rw [show entryProduct (diagonalRapidity t) (i::w) =
        slotEntry (diagonalRapidity t) i * entryProduct (diagonalRapidity t) w from rfl,
      show entryProduct 1 (i::w) = slotEntry 1 i * entryProduct 1 w from rfl,
      entry_diagonal,ih,List.map_cons,List.sum_cons,mul_add,Real.exp_add,Complex.ofReal_mul,
      mul_mul_mul_comm]

theorem Compose.diagonal_spectrum (poly : tensorOrbits A) (x : V) :
    ∃ (s : Finset ℝ) (a : ℝ → V), x = ∑ k ∈ s, a k ∧
      ∀ k ∈ s, ∀ t, A (diagonalRapidity t) (a k) = (Real.exp (t*k) : ℂ) • a k := by
  classical
  obtain ⟨n,w,b,h⟩ := poly x
  let j (i : Fin n) := ((w i).map slotGrade).sum
  let a (k : ℝ) := ∑ i ∈ Finset.univ.filter (fun i => j i = k), entryProduct 1 (w i) • b i
  refine ⟨Finset.univ.image j,a,expansion_spectrum A diagonal_zero diagonal_product x _ _ ?_⟩
  intro t
  rw [h,← Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold a
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : ((w i).map slotGrade).sum = k := (Finset.mem_filter.mp hi).2
  rw [product_diagonal,hk,mul_smul]

theorem Compose.lab_spectrum (poly : tensorOrbits A) (hz : direction z 0 = 1) (x : V) :
    ∃ (s : Finset ℝ) (a : ℝ → V), x = ∑ k ∈ s, a k ∧
      ∀ k ∈ s, ∀ t, A (labBoost z t) (a k) = (Real.exp (t*k) : ℂ) • a k := by
  let r := (spinTurn z (axis_companion hz)).val
  obtain ⟨s,b,h,eig⟩ := diagonal_spectrum poly ((A r).symm x)
  refine ⟨s,fun k => A r (b k),?_,?_⟩
  · rw [← map_sum,← h,LinearEquiv.apply_symm_apply]
  intro k hk t
  have mul : labBoost z t * r = r * diagonalRapidity t := diagonal_turn hz t
  rw [← LinearEquiv.mul_apply,← map_mul,mul,map_mul,LinearEquiv.mul_apply,eig k hk,map_smul]

#print axioms XuGap.Compose.entry_diagonal
#print axioms XuGap.Compose.product_diagonal
#print axioms XuGap.Compose.diagonal_spectrum
#print axioms XuGap.Compose.lab_spectrum
end XuGap

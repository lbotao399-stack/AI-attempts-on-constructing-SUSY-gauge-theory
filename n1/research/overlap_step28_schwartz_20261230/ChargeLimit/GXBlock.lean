import ChargeLimit.GXProduct
import ChargeLimit.GDTheorem

/-! Rectangular Fourier blocks indexed by the incoming momentum and a permutation of the mesh. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FiniteDet

open Matrix
open Annulus (axis)
open Infrared (z)
variable {I J K M : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype M] [DecidableEq M]
  {σ τ : Equiv.Perm M} {p : M → Space} {u v w : Space} {h l : ℝ} {i j : Fin 4}

def slot (σ : Equiv.Perm M) (X : M → Mat I J) : Mat (M × I) (M × J) :=
  of fun p q => if p.1 = σ q.1 then X q.1 p.2 q.2 else 0

omit [Fintype I] [Fintype K] in
lemma slot_mul (σ τ : Equiv.Perm M) (X : M → Mat I J) (Y : M → Mat J K) :
    slot σ X * slot τ Y = slot (τ.trans σ) (fun k => X (τ k) * Y k) := by
  ext p q
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (τ q.1)]
  · by_cases h : p.1 = σ (τ q.1) <;> simp [slot,h,Matrix.mul_apply]
  · intro b _ hb
    simp [slot,hb]
  simp

omit [Fintype I] [Fintype J] [Fintype M] in
lemma slot_add (σ : Equiv.Perm M) (X Y : M → Mat I J) :
    slot σ X + slot σ Y = slot σ (fun k => X k + Y k) := by
  ext p q
  simp only [slot,Matrix.add_apply,Matrix.of_apply]
  split <;> simp

omit [Fintype I] [Fintype J] [Fintype M] in
lemma slot_zero (σ : Equiv.Perm M) :
    slot σ (fun _ => (0:Mat I J)) = 0 := by
  ext
  simp [slot]

omit [Fintype I] [Fintype M] in
lemma slot_one [DecidableEq I] :
    slot (Equiv.refl M) (fun _ => (1:Mat I I)) = 1 := by
  ext ⟨p,a⟩ ⟨q,b⟩
  simp [slot,Matrix.one_apply,ite_and]

omit [Fintype I] [Fintype M] in
lemma slot_stay (X : M → Mat I I) : slot (Equiv.refl M) X = stay X := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [slot,stay,h]

end ChargeLimit.VectorLoop.FiniteDet

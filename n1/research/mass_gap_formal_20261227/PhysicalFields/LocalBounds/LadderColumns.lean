import LocalBounds.SlotPolynomial
import LocalBounds.ModeProjection
/-! The degree-one column and the higher central coefficients
of the divided-power intertwiner give exactly the slots read by
the scalar primitive. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {z : Z} {t : ℝ}

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {x y : V} {r : SL2} {P Q : ℂ → SL2} {X Y : Mat2}

variable (poly : tensorOrbits A) {k : ℕ}

theorem Compose.first_column (h : rightH poly x = x) (top : rightE poly x = 0)
    (fixed : x ∈ undottedFixed poly) :
    ∃ f : Z →ₗ[ℂ] V, (∀ r y, A r (f y) = f (dottedImage r y)) ∧ f (1,0) = x := by
  let f : Z →ₗ[ℂ] V :=
    { toFun := fun z => z.1 • x + z.2 • dividedSlot poly x 1
      map_add' := by intro z w; simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
      map_smul' := by intro a z; simp [smul_add,mul_smul] }
  have eval (z : Z) : f z = slotPolynomial poly 1 x (slotPower 1 z) := by
    simp [f,polynomial_power,Fin.sum_univ_two,spinMonomial,divided_zero]
  refine ⟨f,?_,by simp [f]⟩
  intro r z
  rw [eval,eval]
  exact polynomial_tensor poly (n:=1) (by simpa using h) top fixed r z

theorem Compose.polynomial_middle (x : V) (k : ℕ) :
    slotPolynomial poly (2*k+3) x (middleDotted k) = dividedSlot poly x (k+1) := by
  let j : Fin (2*k+3+1) := ⟨k+1,by omega⟩
  change (∑ i : Fin (2*k+3+1), middleDotted k (0,i) • dividedSlot poly x i.val) = _
  rw [Finset.sum_eq_single j]
  · simp [j,middleDotted]
  · intro i _ ne
    simp [middleDotted,Pi.single_apply,show i ≠ ⟨k+1,by omega⟩ from ne]
  · simp

theorem Compose.middle_column (h : rightH poly x = ((2*k+3:ℕ):ℂ) • x)
    (top : rightE poly x = 0) (fixed : x ∈ undottedFixed poly) (c : ℂ) :
    ∃ J : slotArray (2*k+3) →ₗ[ℂ] V, slotTensor A J ∧
      J (middleDotted k) = c • (rightF poly ^ (k+1)) x := by
  refine ⟨(c*((k+1).factorial:ℂ)) • slotPolynomial poly (2*k+3) x,?_,?_⟩
  · intro r z
    simp only [LinearMap.smul_apply,map_smul,polynomial_tensor poly h top fixed r z]
  · have nz : ((k+1).factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
    rw [LinearMap.smul_apply,polynomial_middle,dividedSlot,smul_smul,mul_assoc,
      mul_inv_cancel₀ nz,mul_one]

theorem Compose.mode_range (f : Z →ₗ[ℂ] V) (k : ℕ)
    (J : ∀ i : ℕ, slotArray (2*i+3) →ₗ[ℂ] V) :
    modeRoot f (Finset.range k) J = f (1,0) + ∑ i ∈ Finset.range k, J i (middleDotted i) := by
  unfold modeRoot
  congr 1
  exact Finset.sum_congr rfl fun i hi => if_pos hi

theorem Compose.mode_append (f : Z →ₗ[ℂ] V) (k : ℕ)
    (J : ∀ i : ℕ, slotArray (2*i+3) →ₗ[ℂ] V) (L : slotArray (2*k+3) →ₗ[ℂ] V) :
    modeRoot f (Finset.range (k+1)) (Function.update J k L) =
      modeRoot f (Finset.range k) J + L (middleDotted k) := by
  rw [mode_range,mode_range,Finset.sum_range_succ,Function.update_self,← add_assoc]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (ne_of_lt (Finset.mem_range.mp hj))]

#print axioms XuGap.Compose.first_column
#print axioms XuGap.Compose.polynomial_middle
#print axioms XuGap.Compose.middle_column
#print axioms XuGap.Compose.mode_range
#print axioms XuGap.Compose.mode_append
end XuGap

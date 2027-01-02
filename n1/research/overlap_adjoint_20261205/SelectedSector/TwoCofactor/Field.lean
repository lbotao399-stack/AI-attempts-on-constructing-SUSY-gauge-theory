import NestedWindows.Zero

/-! A determinant-one transvection preserves the skew form even at a singular matrix. Use the original undivided two-source coefficient throughout. -/
namespace XuGap.TwoCofactor
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N)
    (A : Matrix (Fin N) (Fin N) ℂ) (s : Aᵀ = -A)
    (f g v : Fin N → ℂ)
local notation "u" => v ᵥ* A
local notation "T" => 1 + vecMulVec v (v ᵥ* A)
local notation "e" => fun i : Fin N => (Pi.single i (1:ℂ) : Fin N → ℂ)

def pair := orderedWord N 2 A ![f,g]

include s

theorem skew : A *ᵥ v = -u := by rw [← vecMul_transpose,s,vecMul_neg]

theorem isotropic : u ⬝ᵥ v = 0 := by
  have y := dotProduct_mulVec v A v
  rw [skew A s,dotProduct_neg,dotProduct_comm] at y
  exact neg_eq_self.mp y

theorem determinant : (T).det = 1 := by
  rw [vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,isotropic A s,add_zero]

theorem form : (T)ᵀ * A * T = A := by
  rw [transpose_add,transpose_one,transpose_vecMulVec,add_mul,one_mul,vecMulVec_mul,
    mul_add,mul_one,add_mul,mul_vecMulVec,skew A s,neg_vecMulVec,
    vecMulVec_mul_vecMulVec,isotropic A s,zero_smul]
  simp

theorem invariant :
    pair A (f + (f ⬝ᵥ v) • u) (g + (g ⬝ᵥ v) • u) = pair A f g := by
  have t := RelativeWord.all_degrees A T ![f,g]
  rw [form A s,determinant A s,one_mul] at t
  refine Eq.trans ?_ t
  unfold pair
  congr 1
  funext i
  fin_cases i <;> simp [OrderedBound.rotate,vecMul_add,vecMul_vecMulVec]

end

/-! Bilinearity and the transvection show that a second row of the form v A has zero insertion whenever the first row annihilates v. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N)
    (A : Matrix (Fin N) (Fin N) ℂ) (s : Aᵀ = -A)
    (f g v : Fin N → ℂ)
local notation "u" => v ᵥ* A
local notation "T" => 1 + vecMulVec v (v ᵥ* A)
local notation "e" => fun i : Fin N => (Pi.single i (1:ℂ) : Fin N → ℂ)

open OrderedBound (read less sources)

include h

theorem left (c : ℂ) :
    pair A (f + c • v) g = pair A f g + c * pair A v g := by
  rw [pair,pair,pair,read (less h),read (less h),read (less h),← mul_div_assoc,← add_div]
  unfold OrderedBound.sum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg (fun x => x / _) (Finset.sum_congr rfl fun π _ => ?_)
  simp only [sources,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem right (c : ℂ) :
    pair A f (g + c • v) = pair A f g + c * pair A f v := by
  rw [pair,pair,pair,read (less h),read (less h),read (less h),← mul_div_assoc,← add_div]
  unfold OrderedBound.sum
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg (fun x => x / _) (Finset.sum_congr rfl fun π _ => ?_)
  simp only [sources,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem zero : pair A f 0 = 0 := by
  have t := right h A f 0 0 1
  simpa using t.symm

include s

theorem vanish (p : f ⬝ᵥ v = 0) : pair A f u = 0 := by
  by_cases z : v = 0
  · rw [z,zero_vecMul,zero h]
  obtain ⟨i,a⟩ := Function.ne_iff.mp z
  have y := invariant A s f (e i) v
  rw [p,zero_smul,add_zero,single_dotProduct,one_mul,right h,add_eq_left] at y
  exact (mul_eq_zero.mp y).resolve_left a

theorem coordinate (i : Fin N) :
    pair A f (A i) = f i * pair A (e i) (A i) := by
  have t : (f + (-f i) • e i) ⬝ᵥ e i = 0 := by simp
  have v := vanish h A s _ _ t
  rw [single_one_vecMul,left h] at v
  change pair A f (A i) + -f i * pair A (e i) (A i) = 0 at v
  rw [neg_mul,← sub_eq_add_neg] at v
  exact sub_eq_zero.mp v

end

/-! All diagonal contractions coincide. Their sum is the original trace recurrence, so each equals the undivided Pfaffian with the fixed orientation. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {N r : ℕ} (h : 0+(r+1)*2=N)
    (A : Matrix (Fin N) (Fin N) ℂ) (s : Aᵀ = -A)
    (f g v : Fin N → ℂ)
local notation "u" => v ᵥ* A
local notation "T" => 1 + vecMulVec v (v ᵥ* A)
local notation "e" => fun i : Fin N => (Pi.single i (1:ℂ) : Fin N → ℂ)

include h s

theorem equal (i j : Fin N) :
    pair A (e i) (A i) = pair A (e j) (A j) := by
  by_cases y : i = j
  · rw [y]
  have q : (e i - e j) ⬝ᵥ (e i + e j) = 0 := by
    simp [dotProduct_add,dotProduct_single,y,Ne.symm y]
  have a := vanish h A s _ _ q
  rw [add_vecMul,single_one_vecMul,single_one_vecMul] at a
  change pair A (e i - e j) (A i + A j) = 0 at a
  rw [← one_smul ℂ (A j),right h,coordinate h A s,coordinate h A s _ j] at a
  simp [y,Ne.symm y] at a
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact a)

theorem diagonal (i : Fin N) :
    pair A (e i) (A i) = pfaffianOrdered N A := by
  have d := OrderedBound.trace h A (fun j => Fin.elim0 j)
  have z (l : Fin N) : orderedWord N 2 A (OrderedBound.two A l) =
      pair A (e i) (A i) := equal h A s l i
  simp only [z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at d
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : N ≠ 0)) d

theorem equation : pair A f (g ᵥ* A) = (f ⬝ᵥ g) * pfaffianOrdered N A := by
  have b (B : Finset (Fin N)) :
      pair A f (∑ i ∈ B, g i • A i) = (∑ i ∈ B, f i * g i) * pfaffianOrdered N A := by
    induction B using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,zero h,zero_mul]
    | @insert i B a ih =>
      rw [Finset.sum_insert a,Finset.sum_insert a,add_comm (g i • _),right h,ih,
        coordinate h A s,diagonal h A s]
      ring
  rw [vecMul_eq_sum]
  exact b _

end

/-! Integration by parts for two ordered microscopic sources in the original slot order. The skew hypothesis follows on the nonzero gauge support at all real masses. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (m : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "J" => Equiv.symm (slotOrder n)
local notation "N" => slotCount n
local notation "A" => majoranaMatrix U m
local notation "W" => fieldWord U m 2

theorem count (k : ℕ) [NeZero k] : ∃ r, 0+(r+1)*2 = slotCount k := by
  have a : 0 < k := NeZero.pos _
  have b : 0 < k^4 := by positivity
  rw [slotCount_eq]
  exact ⟨6*k^4-1,by omega⟩

theorem ordered :
    W ![f,g] = pair (orderedMatrix A) (f ∘ J) (g ∘ J) := by
  unfold fieldWord pair
  congr 1
  funext i
  fin_cases i <;> rfl

theorem add (c : ℂ) :
    W ![f,g + c • v] = W ![f,g] + c * W ![f,v] := by
  obtain ⟨r,h⟩ := count n
  rw [ordered,ordered,ordered]
  exact right h _ _ _ _ _

include z in
theorem cofactor :
    W ![f,g ᵥ* A] = (f ⬝ᵥ g) * vacuum U m := by
  obtain ⟨r,h⟩ := count n
  have s : (orderedMatrix A)ᵀ = -orderedMatrix A := by
    rw [← ActualU2VacuumSign.ordered_transpose,actual_majorana_skew β U z]
    rfl
  have t : (f ∘ J) ⬝ᵥ (g ∘ J) = f ⬝ᵥ g := (J).sum_comp (fun i => f i * g i)
  rw [ordered,← NestedWindows.row,← t]
  exact equation h _ s _ _

end

end
end XuGap.TwoCofactor
#print axioms XuGap.TwoCofactor.pair
#print axioms XuGap.TwoCofactor.skew
#print axioms XuGap.TwoCofactor.isotropic
#print axioms XuGap.TwoCofactor.determinant
#print axioms XuGap.TwoCofactor.form
#print axioms XuGap.TwoCofactor.invariant
#print axioms XuGap.TwoCofactor.left
#print axioms XuGap.TwoCofactor.right
#print axioms XuGap.TwoCofactor.zero
#print axioms XuGap.TwoCofactor.vanish
#print axioms XuGap.TwoCofactor.coordinate
#print axioms XuGap.TwoCofactor.equal
#print axioms XuGap.TwoCofactor.diagonal
#print axioms XuGap.TwoCofactor.equation
#print axioms XuGap.TwoCofactor.count
#print axioms XuGap.TwoCofactor.ordered
#print axioms XuGap.TwoCofactor.add
#print axioms XuGap.TwoCofactor.cofactor

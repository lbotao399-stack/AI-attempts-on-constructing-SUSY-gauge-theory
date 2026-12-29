import XuGap.WardMatrices
import XuGap.ExteriorGaussian
import XuGap.LeftDeletion

/-!
# Smooth dependence of every undivided polynomial on the Majorana entries
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {Ω : Type} [TopologicalSpace Ω] {T : LinkFlow Ω} {x : Ω}

theorem along_ordered {N k : ℕ} {b : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hb : ∀ i j, Along T (fun y => b y i j) x) (f : Fin k → Fin N → ℂ) :
    Along T (fun y => orderedWord N k (b y) f) x := by
  by_cases hN : N = 0
  · simp only [orderedWord,dif_pos hN]
    exact along_const _
  by_cases h : k ≤ N ∧ (N-k)%2 = 0
  · let r := (N-k)/2
    let iAt : ℕ → Fin N := fun i => ⟨i%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
    let c := fun π : Equiv.Perm (Fin N) =>
      ((Equiv.Perm.sign π : ℤ):ℂ) * ∏ j : Fin k, f j (π (iAt j.val))
    let a := fun (π : Equiv.Perm (Fin N)) (j : Fin r) (y : Ω) =>
      b y (π (iAt (k+2*j.val))) (π (iAt (k+2*j.val+1)))
    have he (π : Equiv.Perm (Fin N)) : Along T (fun y => ∏ j, a π j y) x :=
      along_prod _ (a π) (fun _ => hb _ _)
    have hp : Along T (fun y => ∑ π, c π * ∏ j, a π j y) x :=
      along_sum _ (fun π y => c π * ∏ j, a π j y)
        (fun π => (along_const _).times (he π))
    simp only [orderedWord,dif_neg hN,if_pos h,div_eq_mul_inv]
    exact hp.times (along_const _)
  · simp only [orderedWord,dif_neg hN,if_neg h]
    exact along_const _

variable {n : ℕ} [NeZero n] {A : Ω → Op n}

theorem Along.blade (h : Along T A x) {k : ℕ} (f : Fin k → Test (Slot n)) :
    Along T (fun y => gaussian (A y) (XuGap.OriginalMeasure.Occupied.blade f)) x := by
  simp only [gaussian_blade]
  exact along_ordered (b := fun y => orderedMatrix (A y)) (fun _ _ => h.entry _ _) _

theorem Along.tail (h : Along T A x) (a : Bra (Slot n)) (l : List (Test (Slot n))) :
    Along T (fun y => gaussian (A y) (a * letters l)) x := by
  induction a using CliffordAlgebra.right_induction generalizing l with
  | algebraMap c =>
    have he := (along_const c).times (h.blade l.get)
    simp only [← letters_blade,List.ofFn_get] at he
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,smul_eq_mul]
    exact he
  | add a b ih jh =>
    simp only [add_mul,map_add]
    exact (ih l).plus (jh l)
  | mul_ι u a ih =>
    change Along T (fun y => gaussian (A y) (a * gen u * letters l)) x
    simp only [mul_assoc,← letters_cons]
    exact ih (u::l)

theorem Along.gaussian_read (h : Along T A x) (a : Bra (Slot n)) :
    Along T (fun y => gaussian (A y) a) x := by
  have hl : letters ([] : List (Test (Slot n))) = 1 := rfl
  simpa only [hl,mul_one] using h.tail a []

#print axioms XuGap.Measured.along_ordered
#print axioms XuGap.Measured.Along.blade
#print axioms XuGap.Measured.Along.tail
#print axioms XuGap.Measured.Along.gaussian_read

end XuGap.Measured

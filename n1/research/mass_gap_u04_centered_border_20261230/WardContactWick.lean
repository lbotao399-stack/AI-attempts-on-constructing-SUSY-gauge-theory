import XuGap.WardContactKet
import XuGap.WardGramPfaffian
import XuGap.WardSeaOrder
import XuGap.WindowWick

/-!
# Matching on equation rows of an arbitrary skew form
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open XuGap.Measured XuGap.Measured.Window XuGap.WardGram
namespace XuGap.WardContact

variable {N k : ℕ} [NeZero N] (A : Kernel N) {I : Type} (u : I → Row N)

def hit (i : I) := raw (u i ᵥ* A)

def link (i j : I) := u i ⬝ᵥ (u j ᵥ* A)

theorem hit_contract (e : Even N) (s : Skew A) :
    Contractions (hit A u) (fun i => remove (u i)) (link A u) (evaluate A) 1 where
  read i := evaluate_contract A e s (u i)
  cross i j := remove_raw (u i) (u j ᵥ* A)
  stop i := remove_empty (u i)

omit [NeZero N] in
theorem packet_row (l : List I) :
    packet (hit A u) (fun _ _ => (0:ℂ)) l 1 =
      packet raw (fun _ _ => (0:ℂ)) (l.map (fun i => u i ᵥ* A)) 1 := by
  induction l with
  | nil => simp only [List.map_nil,packet_empty]
  | cons i l ih =>
    rw [packet_cons,List.map_cons,packet_cons,ih]
    simp only [mark_positions,mul_zero,zero_smul,Finset.sum_const_zero,add_zero]
    rfl

theorem hit_word (e : Even N) (s : Skew A) (f : Fin k → I) :
    ((-1 : ℂ)^(k*(k-1)/2)) * value A (u ∘ f) =
      pfaffianOrdered N A * pairs (link A u) (List.ofFn f) := by
  have h := (hit_contract A u e s).full (fun _ _ => 0) (List.ofFn f)
  rw [packet_row,List.map_ofFn,Sea.right_blade,map_smul,evaluate_blade,evaluate_vacuum,
    smul_eq_mul] at h
  simp only [add_zero] at h
  exact h

theorem hit_square (e : Even N) (s : Skew A) (ha : IsUnit A) (f : Fin k → I) :
    pairs (link A u) (List.ofFn f) ^ 2 = (gram A (u ∘ f)).det := by
  have h := congrArg (fun z : ℂ => z^2) (hit_word A u e s f)
  dsimp only at h
  have h₀ := equation_square A e s k (u ∘ f)
  unfold Formula at h₀
  rw [mul_pow,pow_right_comm,neg_sq,one_pow,one_pow,one_mul,h₀,mul_pow,
    pfaffian_square A e s,mul_comm A.det] at h
  exact (mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp ha).ne_zero h).symm

#print axioms XuGap.WardContact.hit
#print axioms XuGap.WardContact.link
#print axioms XuGap.WardContact.hit_contract
#print axioms XuGap.WardContact.packet_row
#print axioms XuGap.WardContact.hit_word
#print axioms XuGap.WardContact.hit_square

end XuGap.WardContact

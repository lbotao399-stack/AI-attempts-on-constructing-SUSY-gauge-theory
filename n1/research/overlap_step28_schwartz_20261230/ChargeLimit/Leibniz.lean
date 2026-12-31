import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Tactic.Abel

/-! An algebra lemma for iterating *local* actions in two different
orders. The two radii are free. Never multiply two weak limits. -/
noncomputable section
namespace ChargeLimit
variable {D : Type*} [AddCommGroup D] [Module ℂ D]
abbrev EndD (D : Type*) [AddCommGroup D] [Module ℂ D] := Module.End ℂ D

def δ (J A : EndD D) (s : ℂ) := J * A - s • (A*J)

theorem δ_mul (J A B : EndD D) (s t : ℂ) :
    δ J (A*B) (s*t) = δ J A s * B + s • (A * δ J B t) := by
  simp only [δ,mul_assoc,sub_mul,smul_mul_assoc,mul_sub,mul_smul_comm,smul_sub,smul_smul]
  abel

theorem δ_add (J A B : EndD D) (s : ℂ) :
    δ J (A+B) s = δ J A s + δ J B s := by
  simp only [δ,mul_add,add_mul,smul_add]
  abel

theorem δ_scale (J A : EndD D) (s z : ℂ) :
    δ J (z • A) s = z • δ J A s := by
  simp only [δ,mul_smul_comm,smul_mul_assoc,smul_sub,smul_comm s z]

/-- First insert K at the inner radius, then J at the outer one.
The second term reverses the roles while keeping this nesting. -/
def twice (J K : ℕ → EndD D) (i j : ℕ) (A : EndD D) (s : ℂ) :=
  δ (J j) (δ (K i) A s) (-s) + δ (K j) (δ (J i) A s) (-s)

theorem δ_twice_mul (J K A B : EndD D) {s : ℂ} (hs : s*s = 1) (t : ℂ) :
    δ J (δ K (A*B) (s*t)) (-(s*t)) =
      δ J (δ K A s) (-s) * B + -(s • (δ K A s * δ J B t)) +
        (s • (δ J A s * δ K B t) + A * δ J (δ K B t) (-t)) := by
  rw [δ_mul K,δ_add,δ_scale]
  have he := δ_mul J (δ K A s) B (-s) t
  have he' := δ_mul J A (δ K B t) s (-t)
  rw [neg_mul] at he
  rw [mul_neg] at he'
  rw [he,he',neg_smul,smul_add,smul_smul,hs,one_smul]

theorem twice_mul (J K : ℕ → EndD D) (i j : ℕ) (A B : EndD D) {s t : ℂ}
    (hs : s*s = 1)
    (hJA : δ (J i) A s = δ (J j) A s) (hKA : δ (K i) A s = δ (K j) A s)
    (hJB : δ (J i) B t = δ (J j) B t) (hKB : δ (K i) B t = δ (K j) B t) :
    twice J K i j (A*B) (s*t) = twice J K i j A s * B + A * twice J K i j B t := by
  unfold twice
  rw [δ_twice_mul _ _ _ _ hs,δ_twice_mul _ _ _ _ hs]
  simp only [hJA,hKA,hJB,hKB,add_mul,mul_add]
  abel

@[simp] theorem δ_one (J : EndD D) : δ J 1 1 = 0 := by simp [δ]
@[simp] theorem δ_zero (J : EndD D) (s : ℂ) : δ J 0 s = 0 := by simp [δ]
@[simp] theorem twice_one (J K : ℕ → EndD D) (i j : ℕ) : twice J K i j 1 1 = 0 := by
  simp [twice]

end ChargeLimit

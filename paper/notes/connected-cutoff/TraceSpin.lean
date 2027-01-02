import TraceStrip

/-! # Reflection of the Wilson kernel in direction 3

The signed spin permutation is the matrix γ₅ γ₃. The two sign cuts
may be distinct. The hopping relation contains all lattice geometry,
including the change of sign cut under reflection.
-/

namespace Paper.Reflection
open Matrix
noncomputable section
variable {N : ℕ+}

def timeSpin : Fin 4 ≃ Fin 4 where
  toFun := ![2,3,0,1]
  invFun := ![2,3,0,1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def timeSign (s : Fin 4) : ℂ := if s.val < 2 then 1 else -1

theorem timeSign_sq (s : Fin 4) : timeSign s * timeSign s = 1 := by
  unfold timeSign
  split <;> simp

theorem timeSign_star (s : Fin 4) : star (timeSign s) = timeSign s := by
  unfold timeSign
  split <;> simp

theorem timeSpin_matrix (s t : Fin 4) :
    (gammaFive * gamma 3) s t = if timeSpin s = t then timeSign s else 0 := by
  fin_cases s <;> fin_cases t <;>
    simp [Matrix.mul_apply,Fin.sum_univ_four,gammaFive,gamma,timeSpin,timeSign,Fin.ext_iff]

def timeComponent (R : Lattice N ≃ Lattice N) : Component N ≃ Component N :=
  Equiv.prodCongr R (Equiv.prodCongr timeSpin (Equiv.refl (Fin 3)))

theorem timeComponent_apply (R : Lattice N ≃ Lattice N) (x : Lattice N)
    (s : Fin 4) (a : Fin 3) : timeComponent R (x,s,a) = (R x,timeSpin s,a) := rfl

/-- Reindexing by an equivalence and conjugating by scalar signs. -/
def signedPull (e : Component N ≃ Component N) (v : Component N → ℂ)
    (hv : ∀ p, v p * v p = 1) : FieldOp N →ₐ[ℝ] FieldOp N where
  toFun A := Matrix.of fun p q => v p * v q * A (e p) (e q)
  map_zero' := by ext p q; simp
  map_one' := by
    ext p q
    by_cases h : p = q
    · subst q; simp [hv]
    simp [Matrix.one_apply,h]
  map_add' A B := by ext p q; simp [mul_add]
  map_mul' A B := by
    ext p q
    simp only [Matrix.of_apply,Matrix.mul_apply]
    rw [← e.sum_comp (fun i => A (e p) i * B i (e q)),Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      _ = v p * v q * (A (e p) (e i) * B (e i) (e q)) * (v i * v i) := by
        rw [hv,mul_one]
      _ = _ := by ring
  commutes' c := by
    ext p q
    rw [Algebra.algebraMap_eq_smul_one]
    by_cases h : p = q
    · subst q; simp [hv]
    simp [Matrix.one_apply,h]

theorem signedPull_apply (e : Component N ≃ Component N) (v : Component N → ℂ)
    (hv : ∀ p, v p * v p = 1) (A : FieldOp N) (p q : Component N) :
    signedPull e v hv A p q = v p * v q * A (e p) (e q) := rfl

theorem signedPull_star (e : Component N ≃ Component N) (v : Component N → ℂ)
    (hv : ∀ p, v p * v p = 1) (hr : ∀ p, star (v p) = v p) (A : FieldOp N) :
    signedPull e v hv (star A) = star (signedPull e v hv A) := by
  ext p q
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, signedPull_apply,
    star_mul,hr]
  ring

def timePull (R : Lattice N ≃ Lattice N) : FieldOp N →ₐ[ℝ] FieldOp N :=
  signedPull (timeComponent R) (fun p => timeSign p.2.1) (fun _ => timeSign_sq _)

theorem timePull_apply (R : Lattice N ≃ Lattice N) (A : FieldOp N)
    (p q : Component N) : timePull R A p q =
      timeSign p.2.1 * timeSign q.2.1 * A (timeComponent R p) (timeComponent R q) := rfl

theorem timePull_star (R : Lattice N ≃ Lattice N) (A : FieldOp N) :
    timePull R (star A) = star (timePull R A) :=
  signedPull_star _ _ _ (fun _ => timeSign_star _) _

private theorem timePull_spin (R : Lattice N ≃ Lattice N)
    (A B : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ s t, timeSign s * timeSign t * A (timeSpin s) (timeSpin t) = B s t) :
    timePull R (onSpin A) = onSpin B := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases hx : x = y
  · subst y
    simp only [timePull_apply,timeComponent_apply,onSpin,Matrix.of_apply,if_true,
      ← mul_assoc,h]
  simp [timePull_apply,timeComponent_apply,onSpin,hx]

set_option maxHeartbeats 800000 in
theorem timePull_gamma (R : Lattice N ≃ Lattice N) (i : Fin 4) :
    timePull R (onSpin (gamma i)) =
      if i = 3 then -onSpin (gamma i) else onSpin (gamma i) := by
  have h : timePull R (onSpin (gamma i)) =
      onSpin (if i = 3 then -gamma i else gamma i) := by
    apply timePull_spin
    intro s t
    fin_cases i <;> fin_cases s <;> fin_cases t <;>
      simp [gamma,timeSpin,timeSign,Fin.ext_iff]
  rw [h]
  split <;> simp [spin_neg]

theorem timePull_gammaFive (R : Lattice N ≃ Lattice N) :
    timePull R (onSpin gammaFive) = -onSpin gammaFive := by
  rw [← spin_neg]
  apply timePull_spin
  intro s t
  fin_cases s <;> fin_cases t <;> simp [gammaFive,timeSpin,timeSign]

private theorem timeSpin_hopping (cut : Lattice N) (U : GaugeField N) (i : Fin 4)
    (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    timeSign s * timeSign t * hopping cut U i (x,timeSpin s,a) (y,timeSpin t,b) =
      hopping cut U i (x,s,a) (y,t,b) := by
  by_cases hs : s = t
  · subst t; simp [timeSign_sq,hopping]
  simp [hopping,Matrix.one_apply,hs]

variable (cut cut' : Lattice N) (U V : GaugeField N) (R : Lattice N ≃ Lattice N)
variable (h : ∀ (i : Fin 4) (x y : Lattice N) (s t : Fin 4) (a b : Fin 3),
    hopping cut' V i (R x,s,a) (R y,t,b) =
      (if i = 3 then star (hopping cut U i) else hopping cut U i) (x,s,a) (y,t,b))
include h

theorem timePull_hopping (i : Fin 4) :
    timePull R (hopping cut' V i) =
      if i = 3 then star (hopping cut U i) else hopping cut U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [timePull_apply,timeComponent_apply,h]
  split
  · rw [← hop_transpose, Matrix.transpose_apply,Matrix.transpose_apply,
      mul_comm (timeSign s)]
    exact timeSpin_hopping cut U i y x t s b a
  exact timeSpin_hopping cut U i x y s t a b

theorem timePull_wilson : timePull R (wilson cut' V) = wilson cut U := by
  rw [wilson, wilson, map_add, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_sub, map_one, map_smul, map_mul, timePull_star,
    timePull_hopping cut cut' U V R h, timePull_gamma]
  split
  · rw [star_star, add_comm (star _), neg_mul, ← mul_neg, ← smul_neg, neg_sub]
  rfl

theorem timePull_hermitianWilson :
    timePull R (hermitianWilson cut' V) = -hermitianWilson cut U := by
  rw [hermitianWilson,hermitianWilson,map_mul,timePull_gammaFive,
    timePull_wilson cut cut' U V R h,neg_mul]

theorem time_wilson (x y : Lattice N) (s t : Fin 4) (a b : Fin 3) :
    hermitianWilson cut' V (R x,timeSpin s,a) (R y,timeSpin t,b) =
      -(timeSign s * timeSign t * hermitianWilson cut U (x,s,a) (y,t,b)) := by
  have he := congrArg (fun A : FieldOp N => A (x,s,a) (y,t,b))
    (timePull_hermitianWilson cut cut' U V R h)
  simp only [timePull_apply,timeComponent_apply,Matrix.neg_apply] at he
  have hs : timeSign s * timeSign t * (timeSign s * timeSign t) = 1 := by
    rw [mul_mul_mul_comm,timeSign_sq,timeSign_sq,one_mul]
  rw [← mul_neg, ← he, ← mul_assoc, hs, one_mul]

end
end Paper.Reflection

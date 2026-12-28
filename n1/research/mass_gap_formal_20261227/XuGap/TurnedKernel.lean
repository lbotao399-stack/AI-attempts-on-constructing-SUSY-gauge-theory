import XuGap.SeamTurn
import XuGap.FlatEnergy

/-!
# The massless kernel of the common seam turn

The first colour has no invariant section. The other two have
constant sections, independently for every one of the four spins.
-/

noncomputable section
open Matrix
namespace XuGap

variable {n : ℕ} [NeZero n]

theorem turnedBox_flat (n : ℕ) [NeZero n] : flatLinks (turnedBox n) :=
  fun x _ _ h => turnedBox_square x h

theorem periodicCircle_constant (f : ZMod n → ℂ)
    (h : ∀ t, f (t+1) = f t) (t : ZMod n) : f t = f 0 := by
  have hh (k : ℕ) : f (k : ZMod n) = f 0 := by
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih => rw [Nat.cast_succ, h, ih]
  simpa only [ZMod.natCast_zmod_val] using hh t.val

theorem box_constant (f : BoxSite n → ℂ)
    (h : ∀ i x, f (nextSite x i) = f x) (x : BoxSite n) : f x = f 0 := by
  have step (y : BoxSite n) (i : Fin 4) : f y = f (Function.update y i 0) := by
    let g : ZMod n → ℂ := fun t => f (Function.update y i t)
    have hg (t : ZMod n) : g (t + 1) = g t := by
      unfold g
      rw [← nextSite_update, h]
    simpa only [g, Function.update_eq_self] using periodicCircle_constant g hg (y i)
  let y := Function.update (Function.update (Function.update (Function.update x 0 0) 1 0) 2 0) 3 0
  have he : y = 0 := by
    funext j
    fin_cases j <;> simp [y, Function.update]
  calc
    f x = f y := (step x 0).trans ((step _ 1).trans ((step _ 2).trans (step _ 3)))
    _ = f 0 := by rw [he]

def turnedModes (n : ℕ) (w : ChiralPair × Fin 2 → ℂ) : FullSlot n → ℂ :=
  fun a => ![0, w (a.1,0), w (a.1,1)] a.2.2

def readModes (v : FullSlot n → ℂ) (p : ChiralPair × Fin 2) : ℂ :=
  v (p.1,0,p.2.succ)

theorem readModes_left (n : ℕ) (w : ChiralPair × Fin 2 → ℂ) :
    readModes (turnedModes n w) = w := by
  funext ⟨s,a⟩
  fin_cases a <;> rfl

theorem turnedModes_parallel (n : ℕ) [NeZero n] (w : ChiralPair × Fin 2 → ℂ) :
    ∀ i, fullShift (turnedBox n) i *ᵥ turnedModes n w = turnedModes n w := by
  intro i
  funext ⟨s,x,a⟩
  rw [turnedShift_value]
  fin_cases a <;> simp [turnedModes]

theorem turnedModes_zero (n : ℕ) [NeZero n] (w : ChiralPair × Fin 2 → ℂ) :
    physicalOverlap (turnedBox n) *ᵥ turnedModes n w = 0 :=
  (flatLinks_kernel (turnedBox_flat n) _).mpr (turnedModes_parallel n w)

theorem turnedModes_complete {v : FullSlot n → ℂ} (hz : physicalOverlap (turnedBox n) *ᵥ v = 0) :
    turnedModes n (readModes v) = v := by
  have hv := (flatLinks_kernel (turnedBox_flat n) v).mp hz
  have he (s : ChiralPair) (i : Fin 4) (x : BoxSite n) (a : Fin 3) :
      (if a = 0 then spinSeam x i else 1) * v (s,nextSite x i,a) = v (s,x,a) :=
    (turnedShift_value _ _ _ _ _).symm.trans (congrFun (hv i) (s,x,a))
  funext ⟨s,x,a⟩
  have hper (c : Fin 3) (hc : c ≠ 0) : v (s,x,c) = v (s,0,c) :=
    box_constant (fun y => v (s,y,c)) (fun i y => by
      simpa only [if_neg hc, one_mul] using he s i y c) x
  fin_cases a
  · let f : ZMod n → ℂ := fun t => v (s,Function.update x 0 t,0)
    have hi (t : ZMod n) : f t = (if t + 1 = 0 then -1 else 1) * f (t + 1) := by
      simpa only [f, spinSeam, Function.update_self, nextSite_update, if_true] using
        (he s 0 (Function.update x 0 t) 0).symm
    have hh : v (s,x,0) = 0 := by
      simpa only [f, Function.update_eq_self] using seamCircle_zero f hi (x 0)
    exact hh.symm
  · exact (hper 1 (by decide)).symm
  · exact (hper 2 (by decide)).symm

def turnedModesEquiv (n : ℕ) [NeZero n] :
    (ChiralPair × Fin 2 → ℂ) ≃ₗ[ℂ] LinearMap.ker (physicalOverlap (turnedBox n)).mulVecLin where
  toFun w := ⟨turnedModes n w, turnedModes_zero n w⟩
  invFun v := readModes v.val
  left_inv := readModes_left n
  right_inv v := Subtype.ext (turnedModes_complete v.property)
  map_add' w z := by
    apply Subtype.ext
    change turnedModes n (w + z) = turnedModes n w + turnedModes n z
    funext ⟨s,x,a⟩
    fin_cases a <;> simp [turnedModes]
  map_smul' c w := by
    apply Subtype.ext
    change turnedModes n (c • w) = c • turnedModes n w
    funext ⟨s,x,a⟩
    fin_cases a <;> simp [turnedModes]

theorem turnedBox_nullity (n : ℕ) [NeZero n] :
    Module.finrank ℂ (LinearMap.ker (physicalOverlap (turnedBox n)).mulVecLin) = 8 := by
  rw [← (turnedModesEquiv n).finrank_eq, Module.finrank_pi]
  simp [ChiralPair]

theorem turnedBox_det_zero (n : ℕ) [NeZero n] :
    (physicalOverlap (turnedBox n)).det = 0 := by
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨turnedModes n 1, ?_, turnedModes_zero n 1⟩
  intro h
  have he : (1 : ℂ) = 0 := congrFun h ((0,0),0,1)
  exact one_ne_zero he

end XuGap

#print axioms XuGap.turnedBox_flat
#print axioms XuGap.periodicCircle_constant
#print axioms XuGap.box_constant
#print axioms XuGap.readModes_left
#print axioms XuGap.turnedModes_parallel
#print axioms XuGap.turnedModes_zero
#print axioms XuGap.turnedModes_complete
#print axioms XuGap.turnedBox_nullity
#print axioms XuGap.turnedBox_det_zero

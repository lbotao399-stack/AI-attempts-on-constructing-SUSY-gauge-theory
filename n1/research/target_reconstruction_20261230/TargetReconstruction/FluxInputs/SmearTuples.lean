import TargetReconstruction.FluxInputs.SmearLimits

namespace TargetReconstruction.Flux.Smear
open Complex GoT Recon
noncomputable section

variable {k m : ℕ} {V : Type}

/-- Reading the inserted slot recovers its letter. -/
theorem at_slot (l : Fin k → V) (p : V) (r : Fin m → V) :
    middle l p r (slot k m) = p := by simp [middle, slot]

/-- Updating the inserted slot changes only the middle letter. -/
theorem update_slot (l : Fin k → V) (p q : V) (r : Fin m → V) :
    Function.update (middle l p r) (slot k m) q = middle l q r := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Function.update_of_ne (by simp [slot, Fin.ext_iff]; omega)]
    simp [middle]
  · refine Fin.cases ?_ (fun i => ?_) i
    · rw [show Fin.natAdd k (0 : Fin (m+1)) = slot k m from rfl, Function.update_self, at_slot]
    · rw [Function.update_of_ne (by simp [slot, Fin.ext_iff])]
      simp [middle]

/-- Inserting just before the slot prepends the two letters in their original order. -/
theorem insert_left (l : Fin k → V) (p q : V) (r : Fin m → V) :
    (slot k m).castSucc.insertNth (α := fun _ => V) p (middle l q r) =
    middle l p (Fin.cons q r) := by
  refine Fin.insertNth_eq_iff.mpr ⟨(at_slot l p (Fin.cons q r)).symm, ?_⟩
  funext i
  simp only [Fin.removeNth]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [slot, Fin.lt_def])]
    have e : (Fin.castAdd (m+1) i).castSucc = Fin.castAdd (m+1+1) i := rfl
    rw [e]; simp [middle]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [slot, Fin.le_def])]
    have e : (Fin.natAdd k i).succ = Fin.natAdd k i.succ := Fin.ext (by simp; omega)
    rw [e]; simp [middle]

/-- Inserting just after the slot places the new letter second. -/
theorem insert_right (l : Fin k → V) (p q : V) (r : Fin m → V) :
    (slot k m).succ.insertNth (α := fun _ => V) q (middle l p r) =
    middle l p (Fin.cons q r) := by
  have e : (slot k m).succ = Fin.natAdd k (0 : Fin (m+1)).succ := Fin.ext (by simp [slot])
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [e]; simp [middle]
  funext i
  simp only [Fin.removeNth]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [slot, Fin.lt_def])]
    have h : (Fin.castAdd (m+1) i).castSucc = Fin.castAdd (m+1+1) i := rfl
    rw [h]; simp [middle]
  · refine Fin.cases ?_ (fun i => ?_) i
    · change middle l p r (slot k m) = middle l p (Fin.cons q r) ((slot k m).succ.succAbove (slot k m))
      rw [Fin.succAbove_succ_self, at_slot]
      exact (at_slot l p (Fin.cons q r)).symm
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [slot, Fin.le_def])]
      have h : (Fin.natAdd k i.succ).succ = Fin.natAdd k i.succ.succ := Fin.ext (by simp; omega)
      rw [h]; simp [middle]

/-- A pointwise function acts on each part separately. -/
theorem map_middle {B : Type} (f : V → B) (l : Fin k → V) (p : V) (r : Fin m → V) :
    (fun i => f (middle l p r i)) = middle (fun i => f (l i)) (f p) (fun i => f (r i)) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => Fin.cases ?_ (fun j => ?_) i) i <;> simp [middle]

/-- Common shifts act on the two exterior lists with opposite signs after reflection. -/
theorem shift_middle (z : Z k) (w : Z m) (x : E4) (a b c d : ℝ) :
    upAll d (middle (Wedge.bra (upAll a z)) (up b x) (upAll c w)) =
      middle (Wedge.bra (upAll (a-d) z)) (up (b+d) x) (upAll (c+d) w) := by
  funext j μ
  refine Fin.addCases (fun i => ?_) (fun i => Fin.cases ?_ (fun j => ?_) i) j <;>
    by_cases h : μ = 0 <;>
    simp [middle, Wedge.bra, upAll, up, h] <;> ring

/-- A double insertion with two consecutive donor heat steps. -/
theorem shift_pair (z : Z k) (w : Z m) (x y : E4) (a b ε d : ℝ) :
    upAll d (Wedge.pt2 (upAll a z) (upAll b w) ε x y) =
    middle (Wedge.bra (upAll (a-d) z)) (up (ε+d) x)
      (Fin.cons (up (ε+ε+d) y) (upAll (ε+ε+b+d) w)) := by
  rw [Wedge.pt2_eq, upAll_upAll]
  funext j μ
  refine Fin.addCases (fun i => ?_) (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) i) j <;>
    by_cases h : μ = 0 <;>
    simp [middle, Wedge.bra, upAll, up, h] <;> ring

/-- A zero shift fixes every point. -/
theorem up_zero (z : Z k) : upAll 0 z = z := by
  funext i μ; simp [upAll]

end
end TargetReconstruction.Flux.Smear

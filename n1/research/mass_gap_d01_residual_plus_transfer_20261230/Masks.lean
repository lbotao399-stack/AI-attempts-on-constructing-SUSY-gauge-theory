import MassLift.MovingGram

/-! Keep repeated letters and all positions distinct in the ordered change of scalar. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {D : Notes tr}

abbrev Mask (w : Word) := Fin w.length → Bool

def retained : (w : Word) → Mask w → Word
  | [], _ => []
  | p :: w, b =>
    let t := retained w (fun j => b j.succ)
    if b (0 : Fin (w.length+1)) then p :: t else t

def deletion (e : Mark → ℂ) : (w : Word) → Mask w → ℂ
  | [], _ => 1
  | p :: w, b =>
    let c := deletion e w (fun j => b j.succ)
    if b (0 : Fin (w.length+1)) then c else -e p * c

theorem retained_sub (w : Word) (b : Mask w) : (retained w b).Sublist w := by
  induction w with
  | nil => exact List.Sublist.refl _
  | cons p w ih =>
    rw [retained]
    split
    · exact (ih _).cons₂ _
    · exact (ih _).cons _

def expandWord (e : Mark → ℂ) (w : Word) (F : Word → ℂ) : ℂ :=
  ∑ b : Mask w, deletion e w b * F (retained w b)

theorem expand_nil (e : Mark → ℂ) (F : Word → ℂ) : expandWord e [] F = F [] := by
  simp [expandWord,retained,deletion,Mask]

theorem expand_cons (e : Mark → ℂ) (p : Mark) (w : Word) (F : Word → ℂ) :
    expandWord e (p :: w) F = expandWord e w (fun u => F (p :: u)) - e p * expandWord e w F := by
  let b : Bool × Mask w ≃ Mask (p :: w) :=
    Fin.consEquiv (fun _ : Fin (w.length+1) => Bool)
  have hb (a : Bool) (s : Mask w) : b (a,s) = Fin.cons
      (α := fun _ : Fin (w.length+1) => Bool) a s := rfl
  unfold expandWord
  rw [← b.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hb,deletion,retained,Fin.cons_zero,Fin.cons_succ,
    if_true,Bool.false_eq_true,if_false,Finset.mul_sum,neg_mul,mul_assoc,Finset.sum_neg_distrib]
  ring

theorem expand_append (e : Mark → ℂ) (w v : Word) (F : Word → ℂ) :
    expandWord e (w ++ v) F =
    expandWord e w (fun u => expandWord e v (fun t => F (u ++ t))) := by
  induction w generalizing F with
  | nil => simp only [List.nil_append,expand_nil]
  | cons p w ih => simp only [List.cons_append,expand_cons,ih]

theorem expanded {e : Mark → ℂ} {F : Word → Word → ℂ} (h : Translation F e) (w v : Word) :
    F v w = expandWord e w (fun t => F (v ++ t) []) := by
  induction w generalizing v with
  | nil => simp only [expand_nil,List.append_nil]
  | cons p w ih =>
    rw [h,ih,ih,expand_cons]
    simp

theorem wordVal_expanded (R : Renormalization tr) (z z' : Scalar) (i N : ℕ) (w : Word)
    (e : Mark → ℂ) (h : vac tr i N ≠ 0 → ∀ p : Mark, z' i N p.1 p.2 = z i N p.1 p.2 + e p) :
    wordVal R z' i N w = expandWord e w (wordVal R z i N) := by
  rw [← finish R z z' i N e w h,expanded (translate R z i N e)]
  simp only [List.nil_append,start]

#print axioms MassLift.Mask
#print axioms MassLift.retained
#print axioms MassLift.deletion
#print axioms MassLift.retained_sub
#print axioms MassLift.expandWord
#print axioms MassLift.expand_nil
#print axioms MassLift.expand_cons
#print axioms MassLift.expand_append
#print axioms MassLift.expanded
#print axioms MassLift.wordVal_expanded

end MassLift
end

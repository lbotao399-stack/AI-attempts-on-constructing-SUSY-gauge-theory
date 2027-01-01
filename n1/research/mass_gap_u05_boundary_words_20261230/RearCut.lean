import BoundaryWords.CutRecursion

/-! The signed rear contraction has the opposite boundary rule. The parity sign cancels twice at the final letter. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open LatticeMove PairedWords
open scoped Matrix ComplexConjugate
variable {n : ℕ} [NeZero n] {i j : Slot n} {X Y : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {μ : Fin 4}

theorem rear_cons (g : Slot n → ℂ) (i : Slot n) (w : List (Slot n)) :
    rearCut g (FreeAlgebra.ι ℂ i * mon w) =
      FreeAlgebra.ι ℂ i * rearCut g (mon w) - ((-1:ℂ)^w.length * g i) • mon w := by
  rw [← mon_cons,rear_mon,List.length_cons,pow_succ,mul_neg_one,front_cons,
    rear_mon,mul_smul_comm,neg_smul,smul_sub,smul_smul]
  abel

theorem mon_last (w : List (Slot n)) (i : Slot n) :
    mon (w++[i]) = mon w * FreeAlgebra.ι ℂ i := by rw [mon_append,mon_cons,mon_nil,mul_one]

theorem rear_last (g : Slot n → ℂ) (i : Slot n) (w : List (Slot n)) :
    rearCut g (mon w * FreeAlgebra.ι ℂ i) =
      -(rearCut g (mon w) * FreeAlgebra.ι ℂ i) - g i • mon w := by
  have e : (-1:ℂ)^w.length * ((-1:ℂ)^w.length * g i) = g i := by
    rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rw [← mon_last,rear_mon,mon_last,front_last,rear_mon,List.length_append,List.length_singleton,
    pow_succ,mul_neg_one,neg_smul,smul_add,smul_smul,e,smul_mul_assoc]
  abel

theorem rear_right (g : Slot n → ℂ) (i : Slot n) (X : Obs n) :
    rearCut g (X * FreeAlgebra.ι ℂ i) =
      -(rearCut g X * FreeAlgebra.ι ℂ i) - g i • X := by
  induction (mem_mon X) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact rear_last g i w
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [add_mul,map_add,hx,hy,smul_add]
    abel
  | smul c x _ hx => simp only [smul_mul_assoc,map_smul,hx,smul_sub,smul_neg,smul_comm (g i) c]

#print axioms BoundaryWords.rear_cons
#print axioms BoundaryWords.mon_last
#print axioms BoundaryWords.rear_last
#print axioms BoundaryWords.rear_right

end BoundaryWords
end

import ExactContacts.KernelSpin

/-!
# The two spin traces at rank four

The projection is on all slots. The two missing spin entries in
the diagonal sum vanish by the chirality of every zero mode.
-/

noncomputable section
open Filter Topology
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

def FourPositive (D : Op n) : Prop :=
  nullity D = 4 ∧ ∀ z : Test (Slot n), D *ᵥ z = 0 → chir *ᵥ z = z

theorem detected {D : Op n} (g : GW D chir) {p q : Point n} (d : p ≠ q)
    (a : Active D p q) : FourPositive D := ⟨a.1,chirality g d a⟩

omit [NeZero n] in
section

variable {D : Op n}

theorem neg_chir {i : Slot n} (h : ¬ Positive i) (j : Slot n) :
    chir i j = if j = i then -1 else 0 := by
  obtain ⟨x,k,c⟩ := i
  obtain ⟨y,l,d⟩ := j
  change ¬ (k = 0 ∨ k = 1) at h
  fin_cases k <;> fin_cases l <;>
    simp_all [chir,liftSpin,gradingSpin,eq_comm (a := x),eq_comm (a := c)]

theorem FourPositive.no_negative (a : FourPositive D) {i : Slot n} (h : ¬ Positive i)
    (j : Slot n) : zeroProjection D i j = 0 := by
  have k : D *ᵥ (zeroProjection D).col j = 0 := by
    change D *ᵥ (zeroProjection D)ᵀ j = 0
    rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,kills,Matrix.zero_mulVec]
  have b := congrFun (a.2 _ k) i
  simp [Matrix.mulVec,dotProduct,neg_chir h,Matrix.col] at b
  linear_combination -b / 2

theorem sum_positive (f : Slot n → ℂ) (a : ∀ i, ¬ Positive i → f i = 0) :
    (∑ i, f i) = ∑ p : Point n, (f (first p) + f (second p)) := by
  have t (x : Site n) (c : Fin 3) : f (x,2,c) = 0 :=
    a _ (by simp [Positive])
  have u (x : Site n) (c : Fin 3) : f (x,3,c) = 0 :=
    a _ (by simp [Positive])
  simp only [Slot,Point,Fintype.sum_prod_type,Fin.sum_univ_four,first,second,t,u,
    Finset.sum_const_zero,add_zero,Finset.sum_add_distrib]

theorem trace_two (r : Reachable D) (a : FourPositive D) :
    ∑ p : Point n, zeroProjection D (first p) (first p) = 2 := by
  have k := projection_trace D
  rw [a.1,Matrix.trace] at k
  change ∑ i, zeroProjection D i i = ((4:ℕ):ℂ) at k
  rw [sum_positive _ (fun _ h => a.no_negative h _)] at k
  simp only [← r.equal,Finset.sum_add_distrib] at k
  norm_num at k
  linear_combination k / 2

end

end ExactContacts.Marked

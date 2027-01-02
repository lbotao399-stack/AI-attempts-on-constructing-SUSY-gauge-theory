import SkewPairs.Normal

/-! Evaluate the ordered Pfaffian in the paired basis, including the phase. Its fourth power in norm is the Gram determinant. -/
namespace XuGap.MaximumWord
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2PairPfStandard
open scoped Matrix Matrix.Norms.L2Operator
open SkewPairs (paired)
variable {r : ℕ} (A : Matrix (Fin (r*2)) (Fin (r*2)) ℂ)
    (d : Fin (r*2) → ℝ)
    (sk : Aᵀ = -A) (g : Aᴴ * A = diagonal (fun i => (d i : ℂ))) (p : paired A)
local notation "P" => (finProdFinEquiv : PairIndex r ≃ Fin (r*2))
local notation "b" => fun i : Fin r => A (P (i,0)) (P (i,1))

theorem index (i : Fin r) (t : Fin 2) : (P (i,t)).val / 2 = i.val := by
  simp [finProdFinEquiv]
  omega

include sk p

theorem matrix :
    A = Matrix.reindex P P (pairMatrix b) := by
  ext x y
  obtain ⟨⟨i,s⟩,rfl⟩ := (P).surjective x
  obtain ⟨⟨l,t⟩,rfl⟩ := (P).surjective y
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  by_cases e : i=l
  · subst l
    fin_cases s <;> fin_cases t <;> simp [pairMatrix,SkewPairs.zero_diagonal A sk]
    exact SkewPairs.skew A sk _ _
  rw [p _ _ (by rw [index,index]; exact fun h => e (Fin.ext h))]
  simp [pairMatrix,e]

theorem vacuum : pfaffianOrdered (r*2) A = ∏ i, b i := by
  conv => lhs; rw [matrix A sk p]
  exact RelativeWord.standard _

include g

theorem squared (i : Fin r) (s : Fin 2) : d (P (i,s)) = ‖b i‖^2 := by
  rw [← SkewPairs.squares A d sk g (P (i,s))]
  conv => lhs; rw [matrix A sk p,← (P).sum_comp]
  rw [Fintype.sum_prod_type,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · fin_cases s <;> simp [Fin.sum_univ_two,pairMatrix]
  intro l _ h
  simp [pairMatrix,Ne.symm h]

theorem fourth : ‖pfaffianOrdered (r*2) A‖^4 = ∏ i, d i := by
  rw [vacuum A sk p,norm_prod,← Finset.prod_pow,← (P).prod_comp,Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fin.prod_univ_two,squared A d sk g p,squared A d sk g p,← pow_add]

end

/-! Inserting the initial coordinate rows removes the first coordinates of the skew form with no change of sign. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open SkewPairs (paired)
variable {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)

def coordinates (N k : ℕ) (i : Fin k) (l : Fin N) : ℂ :=
  if i.val = l.val then 1 else 0

def suffix (d : Fin N → ℝ) (k : ℕ) :=
  ∏ i, if i.val < k then (1:ℝ) else d i

theorem head (i : Fin k) (t : k ≤ N) :
    coordinates N k i = Pi.single (Fin.castLE t i) (1:ℂ) := by
  funext l
  simp [coordinates,Pi.single_apply,Fin.ext_iff,eq_comm]

theorem peel {r : ℕ} (e : k+r*2=N)
    (W : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) :
    orderedWord (N+1) (k+1) W (coordinates (N+1) (k+1)) =
      orderedWord N k (W.submatrix Fin.succ Fin.succ) (coordinates N k) := by
  have z (i : Fin (N+1)) (h : i≠0) : coordinates (N+1) (k+1) 0 i = 0 :=
    if_neg (fun a => h (Fin.ext a.symm))
  have y : OrderedBound.rest (coordinates (N+1) (k+1)) = coordinates N k := by
    funext i l
    simp [OrderedBound.rest,coordinates]
  rw [OrderedBound.pivot e _ _ z,y,show coordinates (N+1) (k+1) 0 0 = 1 from if_pos rfl,
    one_mul]

theorem reduce (d : Fin (N+1) → ℝ) (k : ℕ) :
    suffix d (k+1) = suffix (fun i : Fin N => d i.succ) k := by
  rw [suffix,suffix,Fin.prod_univ_succ]
  simp

theorem tail {B : Matrix (Fin (N+2)) (Fin (N+2)) ℂ} (p : paired B) :
    paired (B.submatrix (fun i : Fin N => i.succ.succ) (fun i : Fin N => i.succ.succ)) := by
  intro i l h
  apply p
  simp only [Fin.val_succ]
  omega

end

/-! After removing an even initial segment of complete pairs the fourth power in norm is exactly the remaining Gram product. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
open SkewPairs (paired)
variable {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
variable (d : Fin N → ℝ) (sk : Aᵀ = -A)
    (g : Aᴴ * A = diagonal (fun i => (d i : ℂ)))
    (m : Monotone d) (p : paired A) (e : Even N)
    (hk : Even k) (u : k ≤ N)

include sk g m p e hk u in
theorem product :
    ‖orderedWord N k A (coordinates N k)‖^4 = suffix d k := by
  induction k using Nat.twoStepInduction generalizing N with
  | zero =>
    obtain ⟨r,h⟩ := e
    have t : N = r*2 := by omega
    clear h
    subst N
    rw [show coordinates (r*2) 0 = (fun i => Fin.elim0 i) from
      funext fun i => Fin.elim0 i]
    simpa only [pfaffianOrdered,suffix,Nat.not_lt_zero,if_false] using fourth A d sk g p
  | one => simp at hk
  | more k ih _ =>
    cases N with
    | zero => omega
    | succ N =>
      cases N with
      | zero => omega
      | succ n =>
        rw [Nat.even_iff] at e hk
        have he : Even n := Nat.even_iff.mpr (by omega)
        have t : k+(n-k)/2*2=n := by omega
        have y (l : Fin (n+2)) (a : l ≠ Fin.succ (0 : Fin (n+1))) : A 0 l = 0 := by
          by_cases b : l=0
          · rw [b,SkewPairs.zero_diagonal A sk]
          apply p
          have h : l.val ≠ 1 := fun t => a (Fin.ext (by simpa using t))
          have w : l.val ≠ 0 := fun t => b (Fin.ext (by simpa using t))
          simp only [Fin.val_zero]
          omega
        have s := SkewPairs.gram_tail A d sk g y (SkewPairs.equal A d sk g m he)
        rw [peel (k:=k+1) (r:=(n-k)/2) (by omega),peel t,reduce,reduce]
        exact ih _ _ (SkewPairs.skew_tail A sk) s
          (fun _ _ b => m (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr b)))
          (tail p) he (Nat.even_iff.mpr (by omega)) (by omega)

end

end
end XuGap.MaximumWord
#print axioms XuGap.MaximumWord.index
#print axioms XuGap.MaximumWord.matrix
#print axioms XuGap.MaximumWord.vacuum
#print axioms XuGap.MaximumWord.squared
#print axioms XuGap.MaximumWord.fourth
#print axioms XuGap.MaximumWord.coordinates
#print axioms XuGap.MaximumWord.suffix
#print axioms XuGap.MaximumWord.head
#print axioms XuGap.MaximumWord.peel
#print axioms XuGap.MaximumWord.reduce
#print axioms XuGap.MaximumWord.tail
#print axioms XuGap.MaximumWord.product

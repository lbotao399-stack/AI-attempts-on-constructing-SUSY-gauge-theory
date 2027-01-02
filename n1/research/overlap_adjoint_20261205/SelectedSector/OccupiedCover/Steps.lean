import OccupiedCover.Torus

/-! Connectivity of subsets means that a predicate preserved by nearest-neighbor edges propagates across the subset. This admits periodic edges and allows the zero step. -/
namespace XuGap.OccupiedCover
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open ActualNativeFaceSelectorBall851
variable {n : ℕ} [NeZero n] {x y z : Site n} {a b : ℕ}

def neighbor (x y : Site n) : Prop :=
  nativeSupDist x y ≤ 1 ∧ ∃ i, ∀ j, j ≠ i → x j = y j

def joins (s : Finset (Site n)) : Prop :=
  ∀ P : Site n → Prop,
    (∀ x ∈ s, ∀ y ∈ s, neighbor x y → P x → P y) →
      ∀ x ∈ s, ∀ y ∈ s, P x → P y

theorem neighbor.symm (h : neighbor x y) : neighbor y x := by
  obtain ⟨d,i,e⟩ := h
  exact ⟨(distance_reverse _ _).trans d,i,fun j q => (e j q).symm⟩

def offset (i : Fin 4) (q : ℤ) : Index := fun j => if j = i then q else 0

theorem offset_neighbor (x : Site n) (i : Fin 4) (q : ℤ) (h : |q| ≤ 1) :
    neighbor x (torusShift x (offset i q)) := by
  refine ⟨distance_le (r := offset i q) rfl (fun j => ?_),i,
    fun j h => by simp [torusShift,offset,h]⟩
  by_cases a : j = i <;> simp [offset,a,h]

omit [NeZero n] in
theorem split_shift (x : Site n) (r s : Index) :
    torusShift x (r+s) = torusShift (torusShift x r) s := by
  ext i
  simp [torusShift,add_assoc]

theorem reach_offset {P : Site n → Prop} (i : Fin 4) (r : Index)
    (e : r i = 0) (hr : ∀ j, |r j| ≤ (b:ℤ))
    (f : ∀ v w : Index, (∀ j, |v j| ≤ (b:ℤ)) → (∀ j, |w j| ≤ (b:ℤ)) →
      neighbor (torusShift x v) (torusShift x w) → P (torusShift x v) → P (torusShift x w))
    (p : P (torusShift x r)) (a : ℤ) (ha : |a| ≤ (b:ℤ)) :
    P (torusShift x (r + offset i a)) := by
  have bd (q : ℤ) (h : |q| ≤ (b:ℤ)) (j : Fin 4) : |(r+offset i q) j| ≤ (b:ℤ) := by
    by_cases u : j = i
    · simpa [u,offset,e] using h
    · simpa [offset,u] using hr j
  have step (q t : ℤ) (hq : |q| ≤ (b:ℤ)) (ht : |t| ≤ 1) (h : |q+t| ≤ (b:ℤ)) :
      P (torusShift x (r+offset i q)) → P (torusShift x (r+offset i (q+t))) := by
    apply f _ _ (bd q hq) (bd _ h)
    have id : r + offset i (q+t) = (r+offset i q) + offset i t := by
      ext j
      by_cases u : j = i <;> simp [u,offset,add_assoc]
    rw [id,split_shift x (r+offset i q)]
    exact offset_neighbor _ _ _ ht
  induction a using Int.induction_on with
  | zero =>
    have hz : offset i 0 = 0 := by ext; simp [offset]
    simpa [hz] using p
  | succ j ih =>
    have le : |(j:ℤ)| ≤ (b:ℤ) := by rw [abs_le] at ha ⊢; omega
    exact step _ 1 le (by norm_num) ha (ih le)
  | pred j ih =>
    have le : |-(j:ℤ)| ≤ (b:ℤ) := by rw [abs_le] at ha ⊢; omega
    exact step _ (-1) le (by norm_num) ha (ih le)

end
end XuGap.OccupiedCover
#print axioms XuGap.OccupiedCover.neighbor
#print axioms XuGap.OccupiedCover.joins
#print axioms XuGap.OccupiedCover.neighbor.symm
#print axioms XuGap.OccupiedCover.offset
#print axioms XuGap.OccupiedCover.offset_neighbor
#print axioms XuGap.OccupiedCover.split_shift
#print axioms XuGap.OccupiedCover.reach_offset

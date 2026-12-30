import ActualFineRootSeparation
import XuGap.ActualU03NativeConnectedCoverCard948
import OriginalActualReadWindowPathCover948

/-! Literal complete native fine paths/balls. The projected interval
bound counts each physical coordinate only once, even with winding.
This is a support theorem, not an assumption on the altered-law array. -/
namespace Step17Source.Occupied.ConnectedTop
noncomputable section
open scoped BigOperators
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
variable {n : ℕ} [NeZero n]

def projectedBall (b : ℕ) (x : Site n) (j : Fin 4) : Finset (ZMod n) :=
  (actualSiteBall b x).image (fun y => y j)

omit [NeZero n] in
theorem projectedBall_card (b : ℕ) (x : Site n) (j : Fin 4) :
    (projectedBall b x j).card ≤ 2*b+1 := by
  let s := (Finset.univ : Finset (Fin (2*b+1))).image
    (fun k => x j + (((k.val:ℤ)-(b:ℤ)):ZMod n))
  have hs : projectedBall b x j ⊆ s := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨r j,Finset.mem_univ _,by simp [torusShift,actualBoxOffset]⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

def prefixLift (r : ℕ→Index) (k : ℕ) : Index := ∑ i ∈ Finset.range k,r i

omit [NeZero n] in
theorem prefixLift_shift (w : ℕ → Site n) (r : ℕ → Index) (len : ℕ)
    (hstep : ∀ i<len,torusShift n (w i) (r i)=w (i+1)) :
    ∀ k≤len,torusShift n (w 0) (prefixLift r k)=w k := by
  intro k
  induction k with
  | zero => intro _; simp [prefixLift,torusShift_zero]
  | succ k ih =>
    intro hk
    have hk' : k<len := by omega
    rw [prefixLift,Finset.sum_range_succ,←torusShift_add,←prefixLift,ih (by omega)]
    exact hstep k hk'

theorem prefixLift_step_bound (r : ℕ→Index) (len : ℕ)
    (hstep : ∀ i<len,indexNatLength (r i)≤1)
    (j : Fin 4) (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (i : ℕ) (hi : i<len) :
    sgn*(prefixLift r (i+1) j) ≤ sgn*(prefixLift r i j)+1 := by
  have hR : (r i j).natAbs≤1 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (hstep i hi)
  have hR' : -1≤r i j ∧ r i j≤1 := by omega
  unfold prefixLift
  rw [Finset.sum_range_succ,Pi.add_apply]
  rcases hs with he|he <;> rw [he] <;> omega

/-- Exact integer intermediate value: a path starting at zero with
upward increments ≤1 hits every positive intermediate integer. -/
theorem integer_path_hits (v : ℕ→ℤ) (h0 : v 0=0) (len : ℕ)
    (hstep : ∀ i<len,v (i+1)≤v i+1) :
    ∀ k : ℤ,0≤k→k≤v len→∃ i≤len,v i=k := by
  induction len with
  | zero =>
    intro k hk0 hk
    exact ⟨0,by omega,by omega⟩
  | succ len ih =>
    intro k hk0 hk
    by_cases h : k≤v len
    · obtain ⟨i,hi,he⟩ := ih (fun j hj => hstep j (by omega)) k hk0 h
      exact ⟨i,by omega,he⟩
    · have hh := hstep len (by omega)
      exact ⟨len+1,by omega,by omega⟩

def coordinateInterval (x : Site n) (j : Fin 4) (sgn : ℤ) (D : ℕ)
    (k : Fin (D+1)) : ZMod n :=
  x j + (sgn:ZMod n)*(k.val:ZMod n)

omit [NeZero n] in
theorem coordinate_interval_injective (x : Site n) (j : Fin 4) (sgn : ℤ) (D : ℕ)
    (hs : sgn=1 ∨ sgn= -1) (hD : D<n) :
    Function.Injective (coordinateInterval x j sgn D) := by
  intro a b h
  have h1 : (sgn:ZMod n)*(a.val:ZMod n)=(sgn:ZMod n)*(b.val:ZMod n) := add_left_cancel h
  have h2 : (a.val:ZMod n)=(b.val:ZMod n) := by
    rcases hs with hsgn|hsgn <;> simpa [hsgn] using h1
  apply Fin.ext
  have h3:=congrArg ZMod.val h2
  rwa [ZMod.val_natCast_of_lt (by omega:a.val<n),ZMod.val_natCast_of_lt (by omega:b.val<n)] at h3

omit [NeZero n] in
/-- A complete retained fine path, with every actual step and every
vertex covered by the donor's literal native radius-b balls. Each
crossed coordinate is distinct until the first full winding. -/
theorem actual_path_cover_coordinate_charge
    (b : ℕ) (K : Finset (Site n)) (w : ℕ → Site n) (r : ℕ → Index) (len : ℕ)
    (hmove : ∀ i<len,torusShift n (w i) (r i)=w (i+1))
    (hstep : ∀ i<len,indexNatLength (r i)≤1)
    (hcover : ∀ i≤len,w i ∈ K.biUnion (fun c=>actualSiteBall b c))
    (j : Fin 4) (sgn : ℤ) (hs : sgn=1 ∨ sgn= -1) (D : ℕ) (hD : D<n)
    (hspan : (D:ℤ) ≤ sgn*(prefixLift r len j)) :
    D+1 ≤ K.card*(2*b+1) := by
  let I : Finset (ZMod n) := Finset.univ.image (coordinateInterval (w 0) j sgn D)
  have hi : I.card=D+1 := by
    unfold I
    rw [Finset.card_image_of_injective _ (coordinate_interval_injective _ _ _ _ hs hD)]
    simp
  have hsub : I ⊆ K.biUnion fun c=>projectedBall b c j := by
    intro z hz
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hz
    have hk : (k.val:ℤ) ≤ sgn*(prefixLift r len j) := by
      exact (show (k.val:ℤ)≤D by omega).trans hspan
    obtain ⟨i,hil,hki⟩ := integer_path_hits (fun i=>sgn*(prefixLift r i j))
      (by simp [prefixLift]) len (prefixLift_step_bound r len hstep j sgn hs)
      (k.val:ℤ) (by positivity) hk
    obtain ⟨c,hc,hci⟩ := Finset.mem_biUnion.mp (hcover i hil)
    refine Finset.mem_biUnion.mpr ⟨c,hc,Finset.mem_image.mpr ⟨w i,hci,?_⟩⟩
    have e := congrFun (prefixLift_shift w r len hmove i hil) j
    change w 0 j + (prefixLift r i j : ZMod n) = w i j at e
    rw [←e]
    unfold coordinateInterval
    have hr : prefixLift r i j = sgn*k.val := by
      rcases hs with h|h <;> rw [h] at hki ⊢ <;> omega
    rw [hr,Int.cast_mul,Int.cast_natCast]
  rw [←hi]
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul _ _ _ (fun x _=>projectedBall_card b x j))

/-- The sign and truncation select precisely the interval paid on the
native periodic fine lattice, even if the complete path winds. -/
theorem actual_path_cover_abs_charge
    (b : ℕ) (K : Finset (Site n)) (w : ℕ→Site n) (r : ℕ→Index) (len : ℕ)
    (hmove : ∀ i<len,torusShift n (w i) (r i)=w (i+1))
    (hstep : ∀ i<len,indexNatLength (r i)≤1)
    (hcover : ∀ i≤len,w i ∈ K.biUnion (fun c=>actualSiteBall b c))
    (j : Fin 4) :
    min (prefixLift r len j).natAbs (n-1)+1 ≤ K.card*(2*b+1) := by
  let D := min (prefixLift r len j).natAbs (n-1)
  have hn : 0<n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : D<n := by
    exact (min_le_right _ _).trans_lt (by omega)
  by_cases hu : 0≤prefixLift r len j
  · apply actual_path_cover_coordinate_charge b K w r len hmove hstep hcover j 1
      (Or.inl rfl) D hd
    have hx : D≤(prefixLift r len j).natAbs := min_le_left _ _
    exact_mod_cast (show (D:ℤ) ≤ 1*prefixLift r len j by omega)
  · apply actual_path_cover_coordinate_charge b K w r len hmove hstep hcover j (-1)
      (Or.inr rfl) D hd
    have hx : D≤(prefixLift r len j).natAbs := min_le_left _ _
    omega

variable (N : ℕ+)
/-- Complete separated bare-source cover: literal fineSite endpoints and
actual paid b-cover, with interior margin in physical coordinates. Since
the physical fine mesh is a/2, its charge is at least
2 min(δ,2η)/(a(2b+1)). No unconnected cover or bare endpoints suffice. -/
theorem actual_separated_cover_charge (a δ η : ℝ) (ha : 0<a) (hη : 0<η)
    (x y : Paper.Lattice N) (j : Fin 4)
    (hsep : δ≤|Paper.position a y j-Paper.position a x j|)
    (hx : |Paper.position a x j|≤a*(N.val:ℝ)/2-η)
    (hy : |Paper.position a y j|≤a*(N.val:ℝ)/2-η)
    (b : ℕ) (K : Finset (Site (N*2:ℕ+).val))
    (w : ℕ→Site (N*2:ℕ+).val) (r : ℕ→Index) (len : ℕ)
    (hfirst : w 0=Paper.fineSite x) (hlast : w len=Paper.fineSite y)
    (hmove : ∀ i<len,torusShift (N*2:ℕ+).val (w i) (r i)=w (i+1))
    (hstep : ∀ i<len,indexNatLength (r i)≤1)
    (hcover : ∀ i≤len,w i ∈ K.biUnion (fun c=>actualSiteBall b c)) :
    min δ (2*η) ≤ a/2*(2*(b:ℝ)+1)*(K.card:ℝ) := by
  let D := (prefixLift r len j).natAbs
  have hp := prefixLift_shift w r len hmove len (Nat.le_refl _)
  rw [hfirst,hlast] at hp
  have hD := fine_root_shift_separated N a δ η ha hη x y j hsep hx hy _ hp
  have hd' : |(prefixLift r len j:ℝ)|=(D:ℝ) := by simp [D,Nat.cast_natAbs,Int.cast_abs]
  rw [hd'] at hD
  have hs : min δ (2*η)≤a*(N.val:ℝ) := by
    have he := abs_sub (Paper.position a y j) (Paper.position a x j)
    linarith [min_le_left δ (2*η)]
  have hK := actual_path_cover_abs_charge b K w r len hmove hstep hcover j
  have hK' : (min D ((N*2:ℕ+).val-1)+1 : ℕ) ≤ K.card*(2*b+1) := hK
  have hn : 0<(N*2:ℕ+).val := PNat.pos _
  by_cases hsmall : D ≤ (N*2:ℕ+).val-1
  · rw [min_eq_left hsmall] at hK'
    have ht : (D:ℝ)+1 ≤ (K.card:ℝ)*(2*(b:ℝ)+1) := by exact_mod_cast hK'
    calc
      min δ (2*η) ≤ a/2*(D:ℝ) := hD
      _ ≤ a/2*((K.card:ℝ)*(2*(b:ℝ)+1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · rw [min_eq_right (le_of_not_ge hsmall),Nat.sub_add_cancel (by omega : 1≤(N*2:ℕ+).val)] at hK'
    change N.val*2 ≤ K.card*(2*b+1) at hK'
    have ht : 2*(N.val:ℝ) ≤ (K.card:ℝ)*(2*(b:ℝ)+1) := by
      exact_mod_cast (by simpa only [mul_comm 2 N.val] using hK' : 2*N.val ≤ K.card*(2*b+1))
    calc
      min δ (2*η) ≤ a*(N.val:ℝ) := hs
      _ = a/2*(2*(N.val:ℝ)) := by ring
      _ ≤ a/2*((K.card:ℝ)*(2*(b:ℝ)+1)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring

end
end Step17Source.Occupied.ConnectedTop

#print axioms Step17Source.Occupied.ConnectedTop.projectedBall_card
#print axioms Step17Source.Occupied.ConnectedTop.prefixLift_shift
#print axioms Step17Source.Occupied.ConnectedTop.prefixLift_step_bound
#print axioms Step17Source.Occupied.ConnectedTop.integer_path_hits
#print axioms Step17Source.Occupied.ConnectedTop.coordinate_interval_injective
#print axioms Step17Source.Occupied.ConnectedTop.actual_path_cover_coordinate_charge
#print axioms Step17Source.Occupied.ConnectedTop.actual_path_cover_abs_charge
#print axioms Step17Source.Occupied.ConnectedTop.actual_separated_cover_charge

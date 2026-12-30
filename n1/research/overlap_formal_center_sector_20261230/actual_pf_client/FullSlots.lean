import Unique

/-! Ordered finite coordinate enumeration and explicit oriented charge.
Every site has four spins and three colors in spin-major order. -/

set_option autoImplicit false
noncomputable section
open scoped Matrix
namespace Actual1655

variable {v : ℕ}

def slotAt (x : Fin v) (i : Fin 12) : Fin (12*v) :=
  ⟨12*x.val + i.val, by omega⟩

def spinUpper (s t : ℕ) : ℂ :=
  if s = 0 ∧ t = 1 then -1 else if s = 2 ∧ t = 3 then 1 else 0

def spinCharge (s t : ℕ) : ℂ := spinUpper s t - spinUpper t s

def colorCharge (port : Bool) (a b : ℕ) : ℂ :=
  if port then (if a+b = 2 then (if a=b then -1 else 1) else 0)
  else (if a=b then 1 else 0)

def blockCharge (port : Bool) (v : ℕ) : Matrix (Fin (12*v)) (Fin (12*v)) ℂ :=
  Matrix.of fun i j =>
    if i.val / 12 = j.val / 12 then
      spinCharge (i.val % 12 / 3) (j.val % 12 / 3) * colorCharge port (i.val % 3) (j.val % 3)
    else 0

theorem spinCharge_skew (s t : ℕ) : spinCharge t s = -spinCharge s t := by
  rw [spinCharge,spinCharge,neg_sub]

theorem colorCharge_symm (port : Bool) (a b : ℕ) :
    colorCharge port b a = colorCharge port a b := by
  unfold colorCharge
  simp only [Nat.add_comm b a,eq_comm (a := b) (b := a)]

theorem blockCharge_skew (port : Bool) (v : ℕ) :
    (blockCharge port v)ᵀ = -blockCharge port v := by
  ext i j
  simp only [Matrix.transpose_apply,Matrix.neg_apply,blockCharge,Matrix.of_apply]
  rw [spinCharge_skew (i.val % 12 / 3),colorCharge_symm port (i.val % 3),neg_mul]
  simp only [
    eq_comm (a := j.val / 12) (b := i.val / 12)]
  split <;> simp

theorem siteSlots_map (x : Fin v) :
    siteSlots (slotAt x) = (List.finRange 12).map (slotAt x) := by rfl

theorem slotAt_decompose (k : Fin (12*v)) :
    ∃ x : Fin v, ∃ i : Fin 12, slotAt x i = k := by
  refine ⟨⟨k.val / 12, by omega⟩, ⟨k.val % 12, by omega⟩, ?_⟩
  apply Fin.ext
  simp only [slotAt]
  omega

theorem slotAt_increasing (v : ℕ) :
    increasing (chargeSlots slotAt (List.finRange v)) := by
  unfold increasing chargeSlots
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro x _
    rw [siteSlots_map, List.pairwise_map]
    refine (List.sortedLT_finRange 12).pairwise.imp ?_
    intro i j hij
    exact Nat.add_lt_add_left hij _
  · refine (List.sortedLT_finRange v).pairwise.imp ?_
    intro x y h a ha b hb
    rw [siteSlots_map] at ha hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    change 12*x.val+i.val < 12*y.val+j.val
    omega

theorem slotAt_full (v : ℕ) :
    (chargeSlots slotAt (List.finRange v)).toFinset = Finset.univ := by
  apply Finset.eq_univ_iff_forall.mpr
  intro k
  obtain ⟨x,i,rfl⟩ := slotAt_decompose k
  apply List.mem_toFinset.mpr
  refine List.mem_flatMap.mpr ⟨x,List.mem_finRange x,?_⟩
  rw [siteSlots_map]
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩

theorem slotAt_site (x : Fin v) (i : Fin 12) : (slotAt x i).val / 12 = x.val := by
  simp only [slotAt]
  omega

theorem slotAt_inner (x : Fin v) (i : Fin 12) : (slotAt x i).val % 12 = i.val := by
  simp only [slotAt]
  omega

theorem slotAt_color (x : Fin v) (i : Fin 12) : (slotAt x i).val % 3 = i.val % 3 := by
  simp only [slotAt]
  omega

theorem blockCharge_slotAt (port : Bool) (x y : Fin v) (i j : Fin 12) :
    blockCharge port v (slotAt x i) (slotAt y j) =
      if x = y then spinCharge (i.val / 3) (j.val / 3) * colorCharge port (i.val % 3) (j.val % 3)
      else 0 := by
  simp only [blockCharge,Matrix.of_apply,slotAt_site,slotAt_inner,slotAt_color,Fin.ext_iff]

theorem slotAt_eq_iff (x y : Fin v) (k j : Fin 12) :
    slotAt y j = slotAt x k ↔
    x = y ∧ j.val / 3 = k.val / 3 ∧ j.val % 3 = k.val % 3 := by
  simp only [Fin.ext_iff,slotAt]
  omega

theorem blockPartner (port : Bool) (x : Fin v) (i k : Fin 12) (t u : ℂ)
    (spin : ∀ s, spinCharge (i.val / 3) s = if s = k.val / 3 then t else 0)
    (color : ∀ a, colorCharge port (i.val % 3) a = if a = k.val % 3 then u else 0) :
    OnePartner (blockCharge port v) (slotAt x i) (slotAt x k) (t*u) := by
  intro l
  obtain ⟨y,j,rfl⟩ := slotAt_decompose l
  rw [blockCharge_slotAt,spin,color]
  simp only [slotAt_eq_iff]
  split_ifs <;> first | rfl | exact zero_mul _ | exact mul_zero _ | tauto

theorem spinRow0 (s : ℕ) : spinCharge 0 s = if s = 1 then -1 else 0 := by
  simp [spinCharge,spinUpper]

theorem spinRow2 (s : ℕ) : spinCharge 2 s = if s = 3 then 1 else 0 := by
  simp [spinCharge,spinUpper]

theorem realColorRow (a b : ℕ) : colorCharge false a b = if b = a then 1 else 0 := by
  simp [colorCharge,eq_comm]

theorem portColorRow0 (b : ℕ) : colorCharge true 0 b = if b = 2 then 1 else 0 := by
  unfold colorCharge
  rw [if_pos rfl]
  split_ifs <;> first | rfl | omega

theorem portColorRow1 (b : ℕ) : colorCharge true 1 b = if b = 1 then -1 else 0 := by
  unfold colorCharge
  rw [if_pos rfl]
  split_ifs <;> first | rfl | omega

theorem portColorRow2 (b : ℕ) : colorCharge true 2 b = if b = 0 then 1 else 0 := by
  unfold colorCharge
  rw [if_pos rfl]
  split_ifs <;> first | rfl | omega

/-- Six nonzero rows determine the successive pair deletions at each site. -/
theorem blockRows (port : Bool) (x : Fin v) :
    ChargeRows port (blockCharge port v) (slotAt x) := by
  cases port with
  | false =>
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    · simpa using blockPartner false x 0 3 (-1) 1 spinRow0 (realColorRow 0)
    · simpa using blockPartner false x 1 4 (-1) 1 spinRow0 (realColorRow 1)
    · simpa using blockPartner false x 2 5 (-1) 1 spinRow0 (realColorRow 2)
    · simpa using blockPartner false x 6 9 1 1 spinRow2 (realColorRow 0)
    · simpa using blockPartner false x 7 10 1 1 spinRow2 (realColorRow 1)
    · simpa using blockPartner false x 8 11 1 1 spinRow2 (realColorRow 2)
  | true =>
    refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
    · simpa using blockPartner true x 0 5 (-1) 1 spinRow0 portColorRow0
    · simpa using blockPartner true x 1 4 (-1) (-1) spinRow0 portColorRow1
    · simpa using blockPartner true x 2 3 (-1) 1 spinRow0 portColorRow2
    · simpa using blockPartner true x 6 11 1 1 spinRow2 portColorRow0
    · simpa using blockPartner true x 7 10 1 (-1) spinRow2 portColorRow1
    · simpa using blockPartner true x 8 9 1 1 spinRow2 portColorRow2

/-- The unsquared, increasing top coefficient for any finite site count. -/
theorem blockOrientation (port : Bool) (v : ℕ) :
    exponential (blockCharge port v) Finset.univ = (-1)^v := by
  have h := chargeOrientation (exp_vac (blockCharge port v))
    (exp_spread _ (blockCharge_skew port v)) slotAt (List.finRange v)
    (fun x _ => blockRows port x) (slotAt_increasing v)
  rwa [slotAt_full,List.length_finRange] at h

/-- Any wave obeying the original row and vacuum identities has positive
orientation for equal even side lengths. No slot or row hypotheses remain. -/
theorem blockOrientationOfSpread (port : Bool) (n : ℕ)
    {p : Column (Fin (12*((2*n)^4)))} (vac : p ∅ = 1)
    (spread : ChargeSpread (blockCharge port ((2*n)^4)) p) :
    p Finset.univ = 1 :=
  chargeOrientationFull vac spread slotAt (List.finRange _)
    (fun x _ => blockRows port x) (slotAt_increasing _) n List.length_finRange (slotAt_full _)

/-- The canonical mass-one charge matrix, evaluated with the finite pair
exponential, has orientation +1 in both color conventions. -/
theorem blockOrientationFull (port : Bool) (n : ℕ) :
    exponential (blockCharge port ((2*n)^4)) Finset.univ = 1 :=
  blockOrientationOfSpread port n (exp_vac _) (exp_spread _ (blockCharge_skew port _))

#print axioms spinCharge_skew
#print axioms colorCharge_symm
#print axioms blockCharge_skew
#print axioms siteSlots_map
#print axioms slotAt_decompose
#print axioms slotAt_increasing
#print axioms slotAt_full
#print axioms slotAt_site
#print axioms slotAt_inner
#print axioms slotAt_color
#print axioms blockCharge_slotAt
#print axioms slotAt_eq_iff
#print axioms blockPartner
#print axioms spinRow0
#print axioms spinRow2
#print axioms realColorRow
#print axioms portColorRow0
#print axioms portColorRow1
#print axioms portColorRow2
#print axioms blockRows
#print axioms blockOrientation
#print axioms blockOrientationOfSpread
#print axioms blockOrientationFull
end Actual1655

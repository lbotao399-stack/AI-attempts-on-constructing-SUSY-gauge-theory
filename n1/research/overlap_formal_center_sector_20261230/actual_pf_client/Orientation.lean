import PFCore

/-!
The orientation at mass one in site, spin, color order. We use the original
row expansion for an arbitrary ordered minor. The two color metrics are
treated directly, without assuming a change of basis preserves orientation.
-/

set_option autoImplicit false
noncomputable section
namespace Actual1655

variable {I : Type} [LinearOrder I]

/-- The exact input supplied by the skew Pfaffian row theorem. -/
def ChargeSpread (C : Matrix I I ℂ) (p : Finset I → ℂ) : Prop :=
  ∀ s : Finset I, ∀ i ∈ s, rankSign i s * p s =
    ∑ j ∈ s.erase i, C i j * (rankSign j (s.erase i) * p ((s.erase i).erase j))

def OnePartner (C : Matrix I I ℂ) (i j : I) (t : ℂ) : Prop :=
  ∀ k, C i k = if k = j then t else 0

/-- Delete the distinguished slot after a prefix. The sign counts precisely
the preceding slots in the remaining ordered list. -/
theorem prefixDelete (pre : List I) (j : I) (tail : List I)
    (h : increasing (pre ++ j :: tail)) :
    rankSign j (pre ++ j :: tail).toFinset = (-1) ^ pre.length ∧
    (pre ++ j :: tail).toFinset.erase j = (pre ++ tail).toFinset ∧
    increasing (pre ++ tail) := by
  induction pre with
  | nil =>
    obtain ⟨_,ht,hj⟩ := headData h
    refine ⟨headSign h, ?_, ht⟩
    simp [hj]
  | cons x pre ih =>
    rw [List.cons_append] at h
    obtain ⟨lt,more,hx⟩ := headData h
    obtain ⟨sign,del,inc⟩ := ih more
    have l := lt j (by simp)
    rw [List.cons_append,List.cons_append,List.toFinset_cons,lowerSign l hx,sign,
      List.length_cons,pow_succ,Finset.erase_insert_of_ne l.ne,del,List.toFinset_cons]
    refine ⟨by simp, rfl, List.pairwise_cons.mpr ⟨?_, inc⟩⟩
    intro k hk
    apply lt
    rcases List.mem_append.mp hk with hp | ht
    · exact List.mem_append.mpr (.inl hp)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem j ht))

variable {C : Matrix I I ℂ} {p : Finset I → ℂ}

/-- A single row can only pair with one slot. No division is used. -/
theorem stripPair (spread : ChargeSpread C p) {i j : I} {t : ℂ}
    (row : OnePartner C i j t) (pre tail : List I)
    (h : increasing (i :: (pre ++ j :: tail))) :
    p (i :: (pre ++ j :: tail)).toFinset =
      t * ((-1)^pre.length * p (pre ++ tail).toFinset) ∧
    increasing (pre ++ tail) := by
  obtain ⟨_,more,fresh⟩ := headData h
  obtain ⟨sign,del,inc⟩ := prefixDelete pre j tail more
  have eq := spread (i :: (pre ++ j :: tail)).toFinset i (by simp)
  have drop : (i :: (pre ++ j :: tail)).toFinset.erase i =
      (pre ++ j :: tail).toFinset := by
    rw [List.toFinset_cons, Finset.erase_insert fresh]
  rw [headSign h,one_mul,drop] at eq
  have mem : j ∈ (pre ++ j :: tail).toFinset := by simp
  rw [Finset.sum_eq_single_of_mem j mem (fun k _ ne => by rw [row k,if_neg ne,zero_mul]),
    row j,if_pos rfl,sign,del] at eq
  exact ⟨eq,inc⟩

/-- In the port basis the color form has anti-diagonal entries (1,-1,1).
In the real basis it is the identity. Only these three rows are needed. -/
def SpinRows (port : Bool) (C : Matrix I I ℂ) (t : ℂ) (a b c d e f : I) : Prop :=
  if port then
    OnePartner C a f t ∧ OnePartner C b e (-t) ∧ OnePartner C c d t
  else
    OnePartner C a d t ∧ OnePartner C b e t ∧ OnePartner C c f t

/-- In either basis the ordered six-slot Pfaffian multiplier is −t³.
The partner ranks after deleting the head are (4,2,0) or (2,1,0). -/
theorem stripSpin (spread : ChargeSpread C p) {port : Bool} {t : ℂ}
    {a b c d e f : I} (rows : SpinRows port C t a b c d e f)
    (tail : List I) (h : increasing (a::b::c::d::e::f::tail)) :
    p (a::b::c::d::e::f::tail).toFinset = -(t^3) * p tail.toFinset ∧
    increasing tail := by
  cases port with
  | false =>
    change OnePartner C a d t ∧ OnePartner C b e t ∧ OnePartner C c f t at rows
    obtain ⟨rowA,rowB,rowC⟩ := rows
    obtain ⟨eqA,hB⟩ := stripPair spread rowA [b,c] (e::f::tail) h
    obtain ⟨eqB,hC⟩ := stripPair spread rowB [c] (f::tail) hB
    obtain ⟨eqC,ht⟩ := stripPair spread rowC [] tail hC
    refine ⟨?_,ht⟩
    simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at eqA eqB eqC
    rw [eqA,eqB,eqC]
    ring
  | true =>
    change OnePartner C a f t ∧ OnePartner C b e (-t) ∧ OnePartner C c d t at rows
    obtain ⟨rowA,rowB,rowC⟩ := rows
    obtain ⟨eqA,hB⟩ := stripPair spread rowA [b,c,d,e] tail h
    obtain ⟨eqB,hC⟩ := stripPair spread rowB [c,d] tail hB
    obtain ⟨eqC,ht⟩ := stripPair spread rowC [] tail hC
    refine ⟨?_,ht⟩
    simp only [List.cons_append,List.nil_append,List.length_cons,List.length_nil] at eqA eqB eqC
    rw [eqA,eqB,eqC]
    ring

/-- Site first, donor spin next, then color. -/
def siteSlots (u : Fin 12 → I) : List I :=
  [u 0,u 1,u 2,u 3,u 4,u 5,u 6,u 7,u 8,u 9,u 10,u 11]

/-- The upper spin pair has coefficient −1, the lower pair +1. -/
def ChargeRows (port : Bool) (C : Matrix I I ℂ) (u : Fin 12 → I) : Prop :=
  SpinRows port C (-1) (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) ∧
  SpinRows port C 1 (u 6) (u 7) (u 8) (u 9) (u 10) (u 11)

variable {port : Bool}

theorem stripSite (spread : ChargeSpread C p) {u : Fin 12 → I}
    (rows : ChargeRows port C u) (tail : List I)
    (h : increasing (siteSlots u ++ tail)) :
    p (siteSlots u ++ tail).toFinset = -p tail.toFinset ∧ increasing tail := by
  obtain ⟨upper,lower⟩ := rows
  obtain ⟨eqU,hL⟩ := stripSpin spread upper (u 6::u 7::u 8::u 9::u 10::u 11::tail) h
  obtain ⟨eqL,ht⟩ := stripSpin spread lower tail hL
  refine ⟨?_,ht⟩
  simp only [siteSlots,List.cons_append,List.nil_append]
  rw [eqU,eqL]
  ring

variable {Site : Type}

def chargeSlots (point : Site → Fin 12 → I) (sites : List Site) : List I :=
  sites.flatMap (fun x => siteSlots (point x))

/-- Exact sign for any number of site blocks. The row law and vacuum
are the two Pfaffian inputs, supplied by pf_spread and paired_vac. -/
theorem chargeOrientation (vac : p ∅ = 1) (spread : ChargeSpread C p)
    (point : Site → Fin 12 → I) (sites : List Site)
    (rows : ∀ x ∈ sites, ChargeRows port C (point x))
    (h : increasing (chargeSlots point sites)) :
    p (chargeSlots point sites).toFinset = (-1)^sites.length := by
  induction sites with
  | nil => simpa [chargeSlots] using vac
  | cons x xs ih =>
    change increasing (siteSlots (point x) ++ chargeSlots point xs) at h
    obtain ⟨eq,inc⟩ := stripSite spread (rows x List.mem_cons_self) _ h
    change p (siteSlots (point x) ++ chargeSlots point xs).toFinset = _
    rw [eq,ih (fun y hy => rows y (List.mem_cons_of_mem x hy)) inc,
      List.length_cons,pow_succ,mul_neg_one]

/-- Every equal-side four-torus of even side length has the same sign.
The statement concerns the mass-one matrix, independent of the seam positions. -/
theorem chargeEqualSides (vac : p ∅ = 1) (spread : ChargeSpread C p)
    (point : Site → Fin 12 → I) (sites : List Site)
    (rows : ∀ x ∈ sites, ChargeRows port C (point x))
    (h : increasing (chargeSlots point sites))
    (n : ℕ) (size : sites.length = (2*n)^4) :
    p (chargeSlots point sites).toFinset = 1 := by
  have size' : sites.length = 2 * (n * (2*n)^3) := by rw [size]; ring
  rw [chargeOrientation vac spread point sites rows h,size',pow_mul]
  simp

/-- Full top coefficient when the ordered slots cover the field. -/
theorem chargeOrientationFull [Fintype I]
    (vac : p ∅ = 1) (spread : ChargeSpread C p)
    (point : Site → Fin 12 → I) (sites : List Site)
    (rows : ∀ x ∈ sites, ChargeRows port C (point x))
    (h : increasing (chargeSlots point sites))
    (n : ℕ) (size : sites.length = (2*n)^4)
    (full : (chargeSlots point sites).toFinset = Finset.univ) :
    p Finset.univ = 1 := by
  rw [← full]
  exact chargeEqualSides vac spread point sites rows h n size

#print axioms prefixDelete
#print axioms stripPair
#print axioms stripSpin
#print axioms stripSite
#print axioms chargeOrientation
#print axioms chargeEqualSides
#print axioms chargeOrientationFull
end Actual1655

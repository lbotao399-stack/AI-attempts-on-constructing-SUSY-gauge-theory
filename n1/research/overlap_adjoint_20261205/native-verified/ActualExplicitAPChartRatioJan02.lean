import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact periodic stored-link seam ratio: one coordinate of the
actual four-dimensional cut geometry, and arbitrary oriented path
telescoping. A negative step uses its stored positive predecessor.
No independent winding sign. -/
namespace ActualExplicitAPChartRatioJan02

variable {n : ℕ} (hn : 0 < n)

def nxt (x : Fin n) : Fin n :=
  ⟨(x.val+1)%n,Nat.mod_lt _ hn⟩

def cutEdge (c x : Fin n) : ℤ := if x=c then -1 else 1
def cutSite (c x : Fin n) : ℤ := if c.val<x.val then -1 else 1

theorem cutSite_sq (c x : Fin n) :
    cutSite c x * cutSite c x = 1 := by
  unfold cutSite
  split <;> decide

theorem cut_nonwrap (c x : Fin n) (hw : x.val+1<n) :
    cutSite c x * cutSite c (nxt hn x) = cutEdge c x := by
  have hnext : (nxt hn x).val=x.val+1 := Nat.mod_eq_of_lt hw
  rcases lt_trichotomy c.val x.val with hlt|heq|hgt
  · have h2 : c.val < (nxt hn x).val := by omega
    have hn' : x≠c := by intro h; exact (ne_of_gt hlt) (congrArg Fin.val h)
    simp [cutSite,cutEdge,hlt,h2,hn']
  · have hx : x=c := Fin.ext heq.symm
    have h2 : c.val < (nxt hn x).val := by omega
    have h1 : ¬c.val<x.val := by omega
    simp only [cutSite,cutEdge,if_neg h1,if_pos h2,if_pos hx]
    decide
  · have h2 : ¬c.val < (nxt hn x).val := by omega
    have h1 : ¬c.val<x.val := by omega
    have hn' : x≠c := by intro h; exact (ne_of_lt hgt) (congrArg Fin.val h)
    simp [cutSite,cutEdge,h1,h2,hn']

theorem cut_wrap (c x : Fin n) (hw : n≤x.val+1) :
    cutSite c x * cutSite c (nxt hn x) = -cutEdge c x := by
  have hsum : x.val+1=n := by omega
  have hnext : (nxt hn x).val=0 := by
    simp [nxt,hsum]
  have h2 : ¬c.val < (nxt hn x).val := by omega
  by_cases hx:x=c
  · have h1 : ¬c.val<x.val := by simp [hx]
    simp only [cutSite,cutEdge,if_neg h1,if_neg h2,if_pos hx]
    decide
  · have hne:c.val≠x.val := by intro he; exact hx (Fin.ext he.symm)
    have h1:c.val<x.val := by omega
    simp [cutSite,cutEdge,h1,h2,hx]

def relativeSite (c d x : Fin n) : ℤ := cutSite c x * cutSite d x

theorem relativeSite_sq (c d x : Fin n) :
    relativeSite c d x * relativeSite c d x=1 := by
  unfold relativeSite
  calc
    _=(cutSite c x * cutSite c x)*(cutSite d x * cutSite d x) := by ac_rfl
    _=1 := by rw [cutSite_sq,cutSite_sq]; decide

theorem positiveStoredLinkRatio (c d x : Fin n) :
    cutEdge c x * cutEdge d x =
      relativeSite c d x * relativeSite c d (nxt hn x) := by
  unfold relativeSite
  rw [show cutSite c x * cutSite d x * (cutSite c (nxt hn x) * cutSite d (nxt hn x)) =
      (cutSite c x * cutSite c (nxt hn x))*(cutSite d x * cutSite d (nxt hn x)) by ac_rfl]
  by_cases hw:x.val+1<n
  · rw [cut_nonwrap hn c x hw,cut_nonwrap hn d x hw]
  · have hw':n≤x.val+1 := by omega
    rw [cut_wrap hn c x hw',cut_wrap hn d x hw']
    exact (neg_mul_neg _ _).symm

/-- A negative edge from nxt x to x reads the SAME stored positive
edge x; inverse sign phase equals itself. -/
theorem negativeStoredPredecessorRatio (c d x : Fin n) :
    cutEdge c x * cutEdge d x =
      relativeSite c d (nxt hn x) * relativeSite c d x := by
  rw [mul_comm (relativeSite c d (nxt hn x))]
  exact positiveStoredLinkRatio hn c d x

section FourDimensional
open scoped BigOperators

abbrev Site4 (n : ℕ) := Fin 4 → Fin n

def relativeSite4 (c d x : Site4 n) : ℤ :=
  ∏ i : Fin 4, relativeSite (c i) (d i) (x i)

def positiveSite4 (x : Site4 n) (j : Fin 4) : Site4 n :=
  Function.update x j (nxt hn (x j))

theorem relativeSite4_sq (c d x : Site4 n) :
    relativeSite4 c d x * relativeSite4 c d x=1 := by
  unfold relativeSite4
  rw [←Finset.prod_mul_distrib]
  simp [relativeSite_sq]

/-- All untouched coordinate signs square to one. The one actual
positive stored link is the entire AP chart transition along this
edge, with no extra per-dimension or winding phase. -/
theorem positiveStoredLinkRatio4 (c d x : Site4 n) (j : Fin 4) :
    cutEdge (c j) (x j) * cutEdge (d j) (x j)=
      relativeSite4 c d x * relativeSite4 c d (positiveSite4 hn x j) := by
  rw [positiveStoredLinkRatio hn]
  unfold relativeSite4
  rw [←Finset.prod_mul_distrib]
  rw [Finset.prod_eq_single j]
  · simp [positiveSite4]
  · intro i hi hij
    simp [positiveSite4,Function.update_of_ne hij,relativeSite_sq]
  · simp

theorem negativeStoredPredecessorRatio4 (c d x : Site4 n) (j : Fin 4) :
    cutEdge (c j) (x j) * cutEdge (d j) (x j)=
      relativeSite4 c d (positiveSite4 hn x j) * relativeSite4 c d x := by
  rw [mul_comm (relativeSite4 c d (positiveSite4 hn x j))]
  exact positiveStoredLinkRatio4 hn c d x j

end FourDimensional

section ActualPath
variable {V : Type} {E : V→V→Type}
variable (a b : ∀ {x y},E x y→ℤ) (s : V→ℤ)
inductive Path (E : V→V→Type) : V→V→Type where
  | nil (x : V) : Path E x x
  | cons {x y z : V} : E x y→Path E y z→Path E x z

def Path.factor (f : ∀ {x y},E x y→ℤ) : ∀ {x y},Path E x y→ℤ
  | _,_,.nil _=>1
  | _,_,.cons e p=>f e * factor f p

/-- The exact path-level seam ratio: depends only on endpoints,
including paths with full periodic winding. -/
theorem orientedPathRatio
    (hs : ∀ x,s x*s x=1)
    (h : ∀ {x y} (e:E x y),a e*b e=s x*s y)
    {x y:V}(p:Path E x y) :
    p.factor a * p.factor b=s x*s y := by
  induction p with
  | nil x => simp [Path.factor,hs]
  | @cons x y z e p ih =>
    simp only [Path.factor]
    rw [show a e * p.factor a * (b e * p.factor b)=
      (a e*b e)*(p.factor a*p.factor b) by ac_rfl, h e,ih]
    rw [show s x*s y*(s y*s z)=s x*(s y*s y)*s z by ac_rfl,hs]
    simp

end ActualPath
end ActualExplicitAPChartRatioJan02
#print axioms ActualExplicitAPChartRatioJan02.positiveStoredLinkRatio
#print axioms ActualExplicitAPChartRatioJan02.negativeStoredPredecessorRatio
#print axioms ActualExplicitAPChartRatioJan02.relativeSite4_sq
#print axioms ActualExplicitAPChartRatioJan02.positiveStoredLinkRatio4
#print axioms ActualExplicitAPChartRatioJan02.negativeStoredPredecessorRatio4
#print axioms ActualExplicitAPChartRatioJan02.orientedPathRatio

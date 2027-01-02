import PhysicalKeys.Atlas
import PhysicalKeys.Exchange

/-! Disjoint read sets exclude cross-contractions in both directions and common nonzero exterior targets, even at independently chosen fields. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)
open OccupiedCover ActualFiniteSU2OverlapU01 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m a : ℕ} [NeZero m]
    {U : Ω → Config m} {X : Fin N → Site m} {Z : Y → Site m}
    {D : letter A C k → chains m}
variable [LinearOrder Y]
    {v w : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {p r : List (letter A C k)} (g : assigned A C k U X Z a D)
    (hp : contained A C k X a D p v) (hr : contained A C k X a D r w)
    (sep : Disjoint v w)

include g hp hr sep in
theorem separate_entries (h : ℝ) (x y : Ω) (i : letter A C k) (hi : i ∈ p)
    (j : letter A C k) (hj : j ∈ r) :
    contraction A C k h x i j = 0 ∧ contraction A C k h y j i = 0 ∧
      ∀ z, openRead A C k x i.1 z i.2 = 0 ∨ openRead A C k y j.1 z j.2 = 0 := by
  have e (z : Site m) (u : (D i).hits a (X i.1) z) (t : (D j).hits a (X j.1) z) : False :=
    Finset.disjoint_left.mp sep (hp i hi (read_inside u)) (hr j hj (read_inside t))
  refine ⟨?_,?_,?_⟩
  · have b : pairRead A C k x i.1 j.1 i.2 j.2 = 0 := by
      by_contra hn
      exact e _ ((g.localReads i).partner x j.1 j.2 hn) ((D j).root _ _)
    rw [contraction,b,zero_div]
  · have b : pairRead A C k y j.1 i.1 j.2 i.2 = 0 := by
      by_contra hn
      exact e _ ((D i).root _ _) ((g.localReads j).partner y i.1 i.2 hn)
    rw [contraction,b,zero_div]
  · intro z
    by_contra! hn
    exact e _ ((g.localReads i).target x z hn.1) ((g.localReads j).target y z hn.2)

include g hp hr sep in
theorem cross (h : ℝ) (x : Ω) :
    ∀ i ∈ p, ∀ j ∈ r, contraction A C k h x i j = 0 ∧ contraction A C k h x j i = 0 := by
  intro i hi j hj
  obtain ⟨b,c,_⟩ := separate_entries A C k g hp hr sep h x x i hi j hj
  exact ⟨b,c⟩

open ActualWickSeparateComponent851
variable [Fintype Y]

include g hp hr sep in
theorem factor (h : ℝ) (x : Ω) :
    state A C k h x (p ++ r) = state A C k h x p * state A C k h x r := by
  classical
  exact actualSeparatedPhysicalWickOutput _ _ p r fun i hi j hj =>
    (cross A C k g hp hr sep h x i hi j hj).1

include g hp hr sep in
theorem graded (h : ℝ) (x : Ω) (pre post : List (letter A C k)) :
    state A C k h x (pre ++ (p ++ (r ++ post))) =
      ((-1:ℂ)^(p.length*r.length)) • state A C k h x (pre ++ (r ++ (p ++ post))) := by
  classical
  exact swap_records _ _ pre p r post (cross A C k g hp hr sep h x)

include g hp hr sep in
theorem even (h : ℝ) (x : Ω) (pre post : List (letter A C k)) (e : Even p.length) :
    state A C k h x (pre ++ (p ++ (r ++ post))) =
      state A C k h x (pre ++ (r ++ (p ++ post))) := by
  classical
  exact swap_even _ _ pre p r post (cross A C k g hp hr sep h x) e

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.separate_entries
#print axioms XuGap.PhysicalKeys.cross
#print axioms XuGap.PhysicalKeys.factor
#print axioms XuGap.PhysicalKeys.graded
#print axioms XuGap.PhysicalKeys.even

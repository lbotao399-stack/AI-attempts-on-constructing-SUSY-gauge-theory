import NativeWindow.Zero

/-! A check independent of the open leaves. One cap works for all slower divergent schedules. The zero test does not require mass comparison or equality of the two field maps. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

def Below (l m : ℕ → ℕ) := ∀ᶠ i in atTop, l i ≤ m i

theorem slower {Q : ℕ → ℕ → Prop} {l : ℕ → ℕ} (h : Before Q m) (u : Below l m) :
    Before Q l := by
  filter_upwards [h,u] with i b e
  exact fun j v => b j (v.trans e)

theorem robust_open (a : Respect B) (k : ℕ) :
    BoundedTests B o ↔ ∃ m, Rising k m ∧
      ∀ l, Below l m → ∀ p : Tendsto l atTop atTop, AtWindow B o p := by
  constructor
  · rintro ⟨r,s,h⟩
    obtain ⟨m,b,t⟩ := NativeWindow.choose k h
    exact ⟨m,b,fun _ u p => ⟨both (slower t u) p a,rows (slower t u) p a⟩⟩
  · rintro ⟨m,b,h⟩
    exact recover a b.2.2 (h m (Eventually.of_forall fun _ => le_rfl) b.2.2)

def ZeroWindow (B : Notes P.tr) (o : Ordered.Fields P) (p : Tendsto m atTop atTop) : Prop :=
  ContactIsLowerN (tr := massless P.tr) B.G (notes B m).R (notes B m).z
    (atZero (fields o p).R0) (fields o p).z0 ∧
  ReflectionPositiveO ((fields o p).notes (notes B m))

theorem robust_zero (a : Respect B) (k : ℕ) :
    ZeroTests B o ↔ ∃ m, Rising k m ∧
      ∀ l, Below l m → ∀ p : Tendsto l atTop atTop, ZeroWindow B o p := by
  constructor
  · rintro ⟨s,t⟩
    obtain ⟨m,b,h⟩ := NativeWindow.choose k t
    refine ⟨m,b,fun l u p => ?_⟩
    have e := slower h u
    refine ⟨?_,positive (m := l) (D := o.notes B) a (e.top.mono fun _ y => y.2)⟩
    exact lowerN (m := l) (r := s) (R := B.R) (R' := atZero o.R0) (z := B.z) (z' := o.z0)
      a.1 (e.mono (R := zeroAt B o s) fun _ _ v => v.1)
  · rintro ⟨m,b,h⟩
    obtain ⟨v,r⟩ := h m (Eventually.of_forall fun _ => le_rfl) b.2.2
    obtain ⟨s,e⟩ := needed (G := B.G) (R := B.R) (R' := atZero o.R0)
      (z := B.z) (z' := o.z0) b.2.2 v
    exact ⟨fun _ => s,fun d => (e d).and (row_needed (D := o.notes B) b.2.2 a r d)⟩

end NativeStages

#print axioms NativeStages.slower
#print axioms NativeStages.robust_open
#print axioms NativeStages.robust_zero

import NativeDelay.Synchronous
import NativeDelay.Chosen
import NativeDelay.Bundle
import NativeDelay.Staircase
import NativeDelay.Failure

/-! Both ordered maps at once. The cutoff for the truncated maps can precede all choices of labels, word lengths and tests. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

variable {T : LatticeGap.Programme} {o : Ordered.Fields T} {A : Notes T.tr}
  {R S : Renormalization T.tr}

theorem two_windows (k : ℕ) {E' : Region} {J' : Columns}
    (a : Implements o.R E J) (b : Implements R E J) (e : Release E)
    (c : Implements o.R0 E' J') (h : Implements S E' J') (g : Release E')
    {Q : ℕ → ℕ → Prop} (f : ∀ d, ∀ᶠ i in atTop, Q d i) :
    ∃ m, Rising k m ∧ (∀ᶠ i in atTop, Q (m i) i) ∧
      Together (truncate o.R m) (truncate R m) ∧
      Together (truncate o.R0 m) (truncate S m) := by
  obtain ⟨m,p,y,w⟩ := protect a b e k fun d => (f d).and (c.agree h g d)
  refine ⟨m,p,y.mono fun _ z => z.1,w,?_⟩
  filter_upwards [y] with i q
  filter_upwards [q.2] with N t
  exact LinearMap.ext fun v => t _ (window_dim _ v)

theorem select_pair {P W : Panels T.tr} {r : ℕ}
    (a : Audited r P) (t : After r (tested P))
    (b : Audited r W) (u : After r (tested W))
    (f : Kept r o.R (cells P) (actual P)) (g : Kept r o.R0 (cells W) (actual W)) :
    ∃ R S : Renormalization T.tr, Aligned R ∧ Aligned S ∧
      Common o.R R ∧ Common o.R0 S ∧
      (FixedWords.ContactN A o → FixedWords.ContactN A (replaceMaps o R S)) ∧
      (ReflectionPositiveO (o.notes A) → ReflectionPositiveO ((replaceMaps o R S).notes A)) ∧
      NullTwist.exteriorTest o.R0 A.G := by
  obtain ⟨B,p⟩ := WeightTurn.exists_lift
  obtain ⟨_,_,j⟩ := a.aligned t
  obtain ⟨_,_,l⟩ := b.aligned u
  obtain ⟨R,⟨_,q,x⟩,_⟩ := j B p
  obtain ⟨S,⟨_,v,y⟩,_⟩ := l B p
  have c := f.common q t.live
  have d := g.common v u.live
  exact ⟨R,S,x,y,c,d,contactN c d,reflection d,
    (g.implements.verified u.release).exterior A.G⟩

end NativeDelay

#print axioms NativeDelay.two_windows
#print axioms NativeDelay.select_pair

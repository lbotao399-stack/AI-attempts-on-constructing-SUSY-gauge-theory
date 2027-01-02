import Su2Spatial.ClosedSeries

/-! The test class is fixed before choosing either subsequence. It contains the finite Borel algebra, its full overlap images, and all iterated finite products and absolutely summable time translates of these tests. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

def quasilocal (m : ℝ) (P : BoxTest) : Prop :=
  ∀ ⦃J : Type⦄ ⦃L : Filter J⦄ ⦃s : J → FixedRegulator⦄,
    controlledCells L s m → uniformLimit L s m P

theorem cellTest.quasi (h : cellTest b P) : quasilocal m P := fun {_ _ _} _ => h.close

theorem quasilocal.add (h : quasilocal m P) (g : quasilocal m Q) : quasilocal m (P+Q) :=
  fun {_ _ _} hs => (h hs).add (g hs)

theorem quasilocal.smul (h : quasilocal m P) (z : ℂ) : quasilocal m (z • P) :=
  fun {_ _ _} hs => (h hs).smul z

theorem quasilocal.mul (h : quasilocal m P) (g : quasilocal m Q) : quasilocal m (P*Q) :=
  fun {_ _ _} hs => (h hs).mul (g hs) hs

theorem quasilocal.dress (h : quasilocal m P) (hm : 0 < m) (hu : m ≤ 1) :
    quasilocal m (fun r => dressSource r overlap (P r)) :=
  fun {_ _ _} hs => (h hs).dress hs hm hu

theorem quasilocal.reflect (h : quasilocal m P) :
    quasilocal m (fun r => reflected r (P r)) := fun {_ _ _} hs => (h hs).reflect

theorem quasilocal.time (h : quasilocal m P) (t : ℤ) :
    quasilocal m (fun r => timeShift r t (P r)) := fun {_ _ _} hs => (h hs).time t

theorem quasilocal.times {F : Fin k → BoxTest} (h : ∀ i, quasilocal m (F i)) (t : Fin k → ℤ) :
    quasilocal m (fun r => timeWord r (fun i => F i r) t) :=
  fun {_ _ _} hs => uniformLimit.times (F:=F) (fun i => h i hs) hs t

theorem quasilocal.smear {F : Fin k → BoxTest} (h : ∀ i, quasilocal m (F i))
    {a : (Fin k → ℤ) → ℂ} (ha : Summable (fun t => ‖a t‖)) :
    quasilocal m (fun r => smearTime r (fun i => F i r) a) :=
  fun {_ _ _} hs => uniformLimit.smear (F:=F) (fun i => h i hs) hs ha

theorem quasilocal.translate (h : quasilocal m P) (y : CoverSite) :
    quasilocal m (fun r => moveSource r (Torus.translate y) (P r)) := by
  intro J L s hs
  have f := h hs
  refine ⟨fun r => ?_,?_⟩
  · obtain ⟨_,hp⟩ := f.finite r
    exact ⟨_, move_presentation (Torus.translate y) hp⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := f.near ε hε
  obtain ⟨d,hd⟩ := list_support (fun _ : Fin 1 => (y,0,0))
  have hy : inCell d y := hd 0
  refine ⟨b+d,_,hX.translate hy,?_⟩
  filter_upwards [hx] with j hj
  have he : moveSource (s j) (Torus.translate y) (P (s j)) -
        moveSource (s j) (Torus.translate y) (X (s j)) =
      moveSource (s j) (Torus.translate y) (P (s j) - X (s j)) := by
    funext U
    simp only [moveSource,Pi.sub_apply,map_sub]
  rw [he]
  apply lt_of_le_of_lt _ hj
  apply le_csInf ((f.finite _).sub (hX.spatial.finite _ m))
  intro i hi
  exact presentation_bounds (move_presentation (Torus.translate y) hi)

end Thermal.Su2Construction
end

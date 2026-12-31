import SectorGap.TurnGeometry
import SectorGap.TurnBumps

/-!
# Moving a separated pair to the origin

The fourth observation compares times r and r+s. At small s/r
that pair has unbounded shape, so translate its first point to zero
before applying the fixed-shape remainder.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex Matrix Set GoT GoT.Theory LatticeGap Recon
open Recon.Fixed hiding op

namespace SectorGap.Turn

variable {T : Theory} {n : ℕ}

def slide (a : E4) (f : Test) : Test :=
  SchwartzMap.compSubConstCLM ℂ (-a) f

theorem slide_apply (a : E4) (f : Test) (y : E4) : slide a f y = f (y+a) := by
  simp [slide,SchwartzMap.compSubConstCLM_apply]

theorem moved {x : E4} {f : ℕ → Test} (h : ShrinksTo x f) (a : E4) :
    ShrinksTo (x - a) (fun j => slide a (f j)) := by
  intro m
  refine ⟨fun y => ?_,?_,?_⟩
  · simpa only [slide_apply] using (h m).1 (y+a)
  · simp only [slide_apply]
    exact (integral_add_right_eq_self (f m) a).trans (h m).2.1
  · refine closure_minimal ?_ Metric.isClosed_closedBall
    intro y hy
    change slide a (f m) y ≠ 0 at hy
    rw [slide_apply] at hy
    have p := (h m).2.2 (subset_tsupport _ hy)
    rwa [Metric.mem_closedBall,← dist_add_right y (x-a) a,sub_add_cancel]

theorem moved_pair (h : Fields T) (V W : T.L) (a : E4) (f g : Test) :
    ⟪(T.Ω : T.H), (T.field V (slide a f) (T.field W (slide a g) T.Ω) : T.H)⟫_ℂ =
      ⟪(T.Ω : T.H), (T.field V f (T.field W g T.Ω) : T.H)⟫_ℂ := by
  have tr (l : Test) (x : E4) : slide a l (x + -a) = l x := by simp [slide_apply]
  have e := h.field_trans V (-a) f _ (tr f) (T.field W g T.Ω)
  have r : (⟨T.U.trans (-a) T.Ω, PoincareRep.trans_mem T.Ω.2 (-a)⟩ : T.U.smooth) =
      T.Ω := Subtype.ext (h.vacuum_trans _)
  have u : (⟨T.U.trans (-a) (T.field W g T.Ω), PoincareRep.trans_mem (T.field W g T.Ω).2 (-a)⟩ :
      T.U.smooth) = T.field W (slide a g) T.Ω := by
    have p := h.field_trans W (-a) g _ (tr g) T.Ω
    rw [r] at p
    exact Subtype.ext p
  rw [u] at e
  rw [← e,← (T.U.trans (-a)).inner_map_map (T.Ω : T.H) (T.field V f (T.field W g T.Ω) : T.H),
    h.vacuum_trans]

def shifted (u v : ℝ) (m : ℕ) : Test :=
  slide (space u) (Profiles.test m (space v))

theorem shifted_shrinks (u v : ℝ) : ShrinksTo (space (v-u)) (shifted u v) := by
  have e : space v - space u = space (v-u) := by
    ext i
    fin_cases i <;> simp [space,EuclideanSpace.single_apply]
  rw [← e]
  exact moved (Profiles.shrinks (space v)) (space u)

theorem shifted_start (u : ℝ) : ShrinksTo 0 (shifted u u) := by
  simpa only [sub_self] using moved (Profiles.shrinks (space u)) (space u)

end SectorGap.Turn

#print axioms SectorGap.Turn.slide_apply
#print axioms SectorGap.Turn.moved
#print axioms SectorGap.Turn.moved_pair
#print axioms SectorGap.Turn.shifted_shrinks
#print axioms SectorGap.Turn.shifted_start

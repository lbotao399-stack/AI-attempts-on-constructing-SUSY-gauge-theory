import FdApprox
import GoT.Lib.Move

/-!
# Weak tests on a common core suffice for compact profiles
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
namespace FieldReconstruction
variable {T : Theory}

variable {W : Submodule ℂ T.U.smooth}

theorem compact_star (r : Core T W) (b : Bound T) (h : WeakStar T W)
    (V : T.L) (f g : Test) (d : HasCompactSupport f) (k : ∀ x, g x = conj (f x))
    (v w : T.U.smooth) :
    ⟪(w : T.H),(T.field V f v : T.H)⟫_ℂ = ⟪(T.field (T.star V) g w : T.H),(v : T.H)⟫_ℂ := by
  obtain ⟨u,a,l⟩ := r v
  obtain ⟨z,p,e⟩ := r w
  have j := (hilbert e).inner (inserted b l V f) (𝕜 := ℂ)
  have m := (inserted b e (T.star V) g).inner (hilbert l) (𝕜 := ℂ)
  exact tendsto_nhds_unique (j.congr (fun n => h V f g d k _ (a n) _ (p n))) m

theorem compact_move (r : Core T W) (b : Bound T) (h : WeakMove T W)
    (V : T.L) (y : E4) (f g : Test) (d : HasCompactSupport f) (k : ∀ x, g (x+y) = f x)
    (v w : T.U.smooth) :
    ⟪(w : T.H),T.U.trans y (T.field V f v)⟫_ℂ =
      ⟪(w : T.H),(T.field V g (T.U.move y v) : T.H)⟫_ℂ := by
  obtain ⟨u,a,l⟩ := r v
  obtain ⟨z,p,e⟩ := r w
  have j := (hilbert e).inner
    (((T.U.trans y).continuous.tendsto _).comp (inserted b l V f)) (𝕜 := ℂ)
  have m := (hilbert e).inner (inserted b (translated l y) V g) (𝕜 := ℂ)
  exact tendsto_nhds_unique (j.congr (fun n => h V y f g d k _ (a n) _ (p n))) m

#print axioms FieldReconstruction.compact_star
#print axioms FieldReconstruction.compact_move
end FieldReconstruction

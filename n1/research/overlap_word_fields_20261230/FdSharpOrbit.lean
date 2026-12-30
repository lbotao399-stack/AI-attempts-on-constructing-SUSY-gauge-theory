import FdSharpWeight

/-!
# Keep all energy orders under real-time translation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue
open InsertionEstimate
namespace FieldReconstruction
variable {T : Theory}

open GoT.Point

def profile (A : MatrixForm T) (V : T.L) (v w : T.U.smooth) : Test →ₗ[ℂ] ℂ where
  toFun f := A V f v w
  map_add' := by
    intro f g
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply]
  map_smul' := by
    intro c f
    rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,RingHom.id_apply]

theorem profile_est {A : MatrixForm T} {V : T.L} {N m : ℕ}
    (b : Bilateral T A V N m) (v w : T.U.smooth) :
    ∃ (C : ℝ) (P : Finset (ℕ × ℕ)), ∀ f, ‖profile A V v w f‖ ≤ C * sn P f := by
  obtain ⟨C,S,-,d⟩ := b
  exact ⟨C * ‖(T.U.energy N v : T.H)‖ * ‖(T.U.energy m w : T.H)‖,S,fun f =>
    (d f v w).trans_eq (by unfold sn; ring)⟩

theorem profile_cont {A : MatrixForm T} {V : T.L} {N m : ℕ}
    (b : Bilateral T A V N m) (f : Test) (v w : T.U.smooth) :
    Continuous (fun t : ℝ => A V (tr (-clock t) f) v w) := by
  obtain ⟨C,S,d⟩ := profile_est b v w
  exact (cont_tr (profile A V v w) S C d f).comp clock_cont.neg

theorem moved_cont (v : T.U.smooth) (k : ℕ) :
    Continuous (fun t : ℝ => (T.U.energy k (T.U.move (-clock t) v) : T.H)) := by
  simp only [move_energy]
  exact (T.U.trans_continuous _).comp clock_cont.neg

theorem moved_norm (v : T.U.smooth) (k : ℕ) (x : E4) :
    ‖(T.U.energy k (T.U.move x v) : T.H)‖ = ‖(T.U.energy k v : T.H)‖ := by
  rw [move_energy]
  exact (T.U.trans x).norm_map _

theorem moved_sum (v : T.U.smooth) (x y : E4) :
    T.U.move x (T.U.move y v) = T.U.move (x+y) v :=
  Subtype.ext (T.U.trans_add _ _ _).symm

theorem moved_zero (v : T.U.smooth) : T.U.move 0 v = v := Subtype.ext (Move.trans_zero T.U _)

#print axioms FieldReconstruction.profile
#print axioms FieldReconstruction.profile_est
#print axioms FieldReconstruction.profile_cont
#print axioms FieldReconstruction.moved_cont
#print axioms FieldReconstruction.moved_norm
#print axioms FieldReconstruction.moved_sum
#print axioms FieldReconstruction.moved_zero
end FieldReconstruction

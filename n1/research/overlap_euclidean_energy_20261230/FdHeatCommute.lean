import FdHeatDeriv
import GoT.Lib.Energy
import ChVRead

/-!
# Spectral heat operators commute with the smooth energy powers
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
namespace FieldReconstruction
variable {T : Theory}

theorem heat_generator (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (e : E4) (v : T.U.smooth) :
    (T.U.gen e (warm B h v) : T.H) = B.read (heat t) (T.U.gen e v) := by
  have a := ((B.read (heat t)).restrictScalars ℝ).hasFDerivAt.comp (0 : E4)
    (Energy.gen_hasFDerivAt T.U v)
  have b := Energy.gen_hasFDerivAt T.U (warm B h v)
  have q : (fun x => T.U.trans x (warm B h v : T.H)) =
      fun x => B.read (heat t) (T.U.trans x (v : T.H)) :=
    funext fun x => (ChiralValues.move_read B (heat_bdd h.le) x v).symm
  rw [q] at b
  have c := b.unique a
  change fderiv ℝ (fun x => T.U.trans x (warm B h v : T.H)) 0 e = _
  rw [q]
  exact congrArg (fun A : E4 →L[ℝ] T.H => A e) c

theorem heat_momentum (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (i : Fin 4) (v : T.U.smooth) :
    T.U.P i (warm B h v) = warm B h (T.U.P i v) := by
  refine Subtype.ext ?_
  change _ • (T.U.gen _ (warm B h v) : T.H) = B.read (heat t) (_ • (T.U.gen _ v : T.H))
  rw [heat_generator,map_smul]

theorem heat_energy (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (k : ℕ) (v : T.U.smooth) :
    T.U.energy k (warm B h v) = warm B h (T.U.energy k v) := by
  induction k with
  | zero => simp [PoincareRep.energy]
  | succ k ih =>
    have e (w : T.U.smooth) :
        T.U.energy (k+1) w = T.U.energy k w + T.U.P 0 (T.U.energy k w) := by
      simp only [PoincareRep.energy,pow_succ',Module.End.mul_apply,LinearMap.add_apply,
        Module.End.one_apply]
    rw [e,e,ih,heat_momentum,Submodule.coe_add,map_add]

#print axioms FieldReconstruction.heat_generator
#print axioms FieldReconstruction.heat_momentum
#print axioms FieldReconstruction.heat_energy
end FieldReconstruction

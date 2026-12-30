import FdDomainClaim
import FdHeatEnd

/-!
# Regularize both sides of a weak Hamiltonian identity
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

theorem graph_symm (k : ℕ) (v w : T.U.smooth) :
    ⟪(T.U.energy k w : T.H),(v : T.H)⟫_ℂ = ⟪(w : T.H),(T.U.energy k v : T.H)⟫_ℂ := by
  induction k generalizing v w with
  | zero => simp [PoincareRep.energy]
  | succ k ih =>
    have e (x : T.U.smooth) : T.U.energy (k+1) x =
        T.U.energy k x + T.U.P 0 (T.U.energy k x) := by
      simp only [PoincareRep.energy,pow_succ',Module.End.mul_apply,LinearMap.add_apply,
        Module.End.one_apply]
    have i (x : T.U.smooth) : T.U.energy (k+1) x =
        T.U.energy k x + T.U.energy k (T.U.P 0 x) := by
      simp only [PoincareRep.energy,pow_succ,Module.End.mul_apply,LinearMap.add_apply,
        Module.End.one_apply,map_add]
    rw [e w,i v,Submodule.coe_add,Submodule.coe_add,inner_add_left,inner_add_right,
      ← Energy.P_symm,ih,ih]

theorem heat_symm (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t) (x y : T.H) :
    ⟪B.read (heat t) x,y⟫_ℂ = ⟪x,B.read (heat t) y⟫_ℂ := by
  rw [B.star _ (heat_bdd h.le)]
  simp only [heat,Complex.conj_ofReal]
  rfl

theorem graph_warm (B : T.U.BorelCalculus) {t : ℝ} (h : 0 < t)
    {v z : T.H} {k : ℕ} (a : ∀ w : T.U.smooth, ⟪(T.U.energy k w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ) :
    T.U.energy k (warm B h v) = warm B h z := by
  apply Move.ext_weak
  intro w
  rw [← graph_symm]
  change ⟪(T.U.energy k w : T.H),B.read (heat t) v⟫_ℂ = ⟪(w : T.H),B.read (heat t) z⟫_ℂ
  rw [← heat_symm B h,← heat_symm B h]
  have j := a (warm B h w)
  rw [heat_energy] at j
  exact j

theorem smooth_dense : SmoothDenseClaim := by
  intro T B v
  apply isClosed_closure.mem_of_tendsto (boundary B v)
  filter_upwards [self_mem_nhdsWithin] with t h
  exact subset_closure (heat_smooth B h v)

#print axioms FieldReconstruction.graph_symm
#print axioms FieldReconstruction.heat_symm
#print axioms FieldReconstruction.graph_warm
#print axioms FieldReconstruction.smooth_dense
end FieldReconstruction

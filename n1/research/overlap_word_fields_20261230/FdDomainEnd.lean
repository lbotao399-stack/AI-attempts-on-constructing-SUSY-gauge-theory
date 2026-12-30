import FdDomainDeriv

/-!
# Completeness of the smooth domain in all energy graph seminorms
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

theorem smooth_ext (B : T.U.BorelCalculus) {v z : T.H}
    (h : ∀ w : T.U.smooth, ⟪(w : T.H),v⟫_ℂ = ⟪(w : T.H),z⟫_ℂ) : v = z := by
  apply ext_inner_left ℂ
  have k : (fun w : T.H => ⟪w,v⟫_ℂ) = (fun w : T.H => ⟪w,z⟫_ℂ) := by
    refine Continuous.ext_on (smooth_dense B) (by fun_prop) (by fun_prop) ?_
    exact fun w a => h ⟨w,a⟩
  exact congrFun k

theorem complete_graph : CompleteGraphClaim := by
  intro T B u a
  choose z h using fun k => cauchySeq_tendsto_of_complete (a k)
  have t : Tendsto (fun n => (u n : T.H)) atTop (𝓝 (z 0)) := by
    simpa [PoincareRep.energy] using h 0
  have e (k : ℕ) (w : T.U.smooth) :
      ⟪(T.U.energy k w : T.H),z 0⟫_ℂ = ⟪(w : T.H),z k⟫_ℂ := by
    have p := (tendsto_const_nhds (x := (T.U.energy k w : T.H))).inner t (𝕜 := ℂ)
    have q := (tendsto_const_nhds (x := (w : T.H))).inner (h k) (𝕜 := ℂ)
    exact tendsto_nhds_unique (p.congr (fun n => graph_symm k (u n) w)) q
  let v : T.U.smooth := ⟨z 0,(weak_powers B _).mp fun k => ⟨z k,e k⟩⟩
  refine ⟨v,fun k => ?_⟩
  have r : (T.U.energy k v : T.H) = z k := by
    refine smooth_ext B (fun w => ?_)
    rw [← graph_symm]
    exact e k w
  refine (tendsto_iff_norm_sub_tendsto_zero.mp (h k)).congr' (Eventually.of_forall fun n => ?_)
  change ‖(T.U.energy k (u n) : T.H) - z k‖ = ‖(T.U.energy k (v-u n) : T.H)‖
  rw [map_sub,Submodule.coe_sub,r,norm_sub_rev]

#print axioms FieldReconstruction.smooth_ext
#print axioms FieldReconstruction.complete_graph
end FieldReconstruction

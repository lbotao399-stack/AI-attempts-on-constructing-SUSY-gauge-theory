import XuGap.CenteredLocal

/-!
# Specialization of the zero-transfer argument to bounded fields

The auxiliary resolution in this file has a single component. It is
used only for the topology of the approximation by local states.
The physical spectral bands are unchanged.
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped SchwartzMap InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def singlePiece (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    EnergyPieces H H where
  piece k := if k = 0 then LinearMap.id else 0
  sep v h := by simpa using h 0
  rapid p v := by
    refine ⟨‖v‖,?_⟩
    rintro _ ⟨k,rfl⟩
    by_cases he : k = 0 <;> simp [he]

theorem singlePiece_p (p : ℕ) (v : H) : (singlePiece H).p p v = ‖v‖ := by
  apply le_antisymm
  · refine (singlePiece H).least fun k => ?_
    by_cases hk : k = 0 <;> simp [singlePiece,hk]
  · simpa [singlePiece] using (singlePiece H).dom p 0 v

structure BoundedOrbit (Y : Momentum → H →L[ℂ] H) where
  strong : ∀ v, Continuous (fun x => Y x v)
  cost : ℝ
  bound : ∀ x, ‖Y x‖ ≤ cost

variable {Y : Momentum → H →L[ℂ] H} (a : BoundedOrbit Y)

def BoundedOrbit.point : PointForm (singlePiece H) where
  read x :=
    { toFun := fun u => (innerSL ℂ u).toLinearMap.comp (Y x).toLinearMap
      map_add' := by
        intro u w
        ext v
        exact inner_add_left _ _ _
      map_smul' := by
        intro z u
        ext v
        exact inner_smul_left _ _ _ }
  continuous u v := continuous_const.inner (a.strong v)
  m := 0
  C := a.cost
  nonneg := (norm_nonneg _).trans (a.bound 0)
  block x _ _ := Y x
  growth x j k := by simpa using a.bound x
  resolve x u v := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ep (j : ℕ) (v : H) : (singlePiece H).piece j v = if j = 0 then v else 0 := by
      by_cases he : j = 0 <;> simp [singlePiece,he]
    change ⟪u,Y x v⟫_ℂ = _
    simp only [ep]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
      · simp
      · intro k _ hk
        simp [hk]
    · intro j _ hj
      simp [hj]

include a in
theorem BoundedOrbit.spatial_test (g : CompactTransfer) (x : Momentum) (τ : ℝ) (v : H) :
    Integrable (fun y => g.f y • Y (x + shellShift τ y) v) :=
  smear_integrable volume g.test
    ((a.strong v).comp (continuous_const.add (shellShift_cont τ)))
    (M := a.cost * ‖v‖) (fun _ => ContinuousLinearMap.le_of_opNorm_le _ (a.bound _) v)

#print axioms XuGap.singlePiece_p
#print axioms XuGap.BoundedOrbit.spatial_test

end XuGap

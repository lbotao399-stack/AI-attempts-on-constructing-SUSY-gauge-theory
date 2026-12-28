import XuGap.RowAssembly

/-!
# Time smearing on the physical domain

The output is determined by its actual projected rows. In particular
the two operations of smear and project are related by a convergent
sum for every input in the common domain.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {m : ℕ} {C : ℝ} {R : UnitResolution H}

variable [CompleteSpace H] {D : Submodule ℂ H} {E : EnergyPieces D H}
  (A : IntervalTable R m C)
  (h : D = R.smooth) (he : ∀ j (u : D), E.piece j u = R.band j u)

def IntervalTable.value (h : D = R.smooth) (E : EnergyPieces D H) (f : TimeTest) (u : D) : D :=
  ⟨A.total E f u,h.ge (A.total_rapid E f u)⟩

include he in
theorem IntervalTable.project (f : TimeTest) (u : D) (j : ℕ) :
    E.piece j (A.value h E f u) = A.row E f u j := by
  rw [he]
  exact A.band_total E f u j

omit [CompleteSpace H] in
theorem pieces_equal (E : EnergyPieces D H) {u v : D}
    (hs : ∀ j, E.piece j u = E.piece j v) : u = v :=
  sub_eq_zero.mp (E.sep _ fun j => by rw [map_sub,hs j,sub_self])

def IntervalTable.operator (h : D = R.smooth)
    (he : ∀ j (u : D), E.piece j u = R.band j u) (f : TimeTest) : Module.End ℂ D where
  toFun := A.value h E f
  map_add' u v := by
    apply pieces_equal E
    intro j
    rw [map_add,A.project h he,A.project h he,A.project h he]
    simp only [IntervalTable.row,map_add]
    exact (A.summable E f u j).tsum_add (A.summable E f v j)
  map_smul' c u := by
    apply pieces_equal E
    intro j
    rw [map_smul,A.project h he,A.project h he]
    simp only [IntervalTable.row,map_smul,RingHom.id_apply]
    rw [(A.summable E f u j).tsum_const_smul]

def IntervalTable.smear (h : D = R.smooth)
    (he : ∀ j (u : D), E.piece j u = R.band j u) : TimeTest →ₗ[ℂ] Module.End ℂ D where
  toFun := A.operator h he
  map_add' f g := by
    apply LinearMap.ext
    intro u
    apply pieces_equal E
    intro j
    change E.piece j (A.value h E (f+g) u) =
      E.piece j (A.value h E f u + A.value h E g u)
    rw [map_add,A.project h he,A.project h he,A.project h he]
    simp only [IntervalTable.row,A.entry_add,ContinuousLinearMap.add_apply]
    exact (A.summable E f u j).tsum_add (A.summable E g u j)
  map_smul' c f := by
    apply LinearMap.ext
    intro u
    apply pieces_equal E
    intro j
    change E.piece j (A.value h E (c • f) u) = E.piece j (c • A.value h E f u)
    rw [map_smul,A.project h he,A.project h he]
    simp only [IntervalTable.row,A.entry_smul,ContinuousLinearMap.smul_apply]
    rw [(A.summable E f u j).tsum_const_smul]

def IntervalTable.timeField (h : D = R.smooth)
    (he : ∀ j (u : D), E.piece j u = R.band j u) : TimeField E m C where
  nonneg := A.nonneg
  flow := A.flow
  unit := A.unit
  block := A.block
  cont := A.cont
  point := A.point
  derivative := A.derivative
  smear := A.smear h he
  resolve f u j := by
    have hr := (A.summable E f u j).hasSum.tendsto_sum_nat
    change Tendsto _ _ (𝓝 (E.piece j (A.value h E f u)))
    rw [A.project h he]
    exact hr

#print axioms XuGap.IntervalTable.project
#print axioms XuGap.pieces_equal

end XuGap

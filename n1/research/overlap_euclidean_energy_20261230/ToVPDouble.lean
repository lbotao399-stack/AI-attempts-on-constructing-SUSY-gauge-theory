import ToVPInput

/-! Independent scales on the two reflected halves remain a unit-mass profile. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace OSInsertion
variable {X : Type} [MeasureSpace X] [MetricSpace X] [SFinite (volume : Measure X)]

theorem double_localized {C : Set X} {x : X} {p : ℕ → X → ℝ} (a : Localized C x p) :
    Localized (C ×ˢ C) (x,x) (double p) := by
  refine ⟨⟨a.at_point,a.at_point⟩,?_,?_⟩
  · intro jk
    have b := a.bump jk.1
    have c := a.bump jk.2
    refine ⟨(b.cont.comp continuous_fst).mul (c.cont.comp continuous_snd),
      fun y => mul_nonneg (b.pos _) (c.pos _),?_,?_⟩
    · intro y hy
      have l := mul_ne_zero_iff.mp (show p jk.1 y.1 * p jk.2 y.2 ≠ 0 from hy)
      exact ⟨b.supp l.1,c.supp l.2⟩
    change (∫ y : X × X, p jk.1 y.1 * p jk.2 y.2 ∂(volume.prod volume)) = 1
    rw [integral_prod_mul,b.unit,c.unit,one_mul]
  intro ε h
  have e := a.shrink ε h
  rw [← prod_atTop_atTop_eq]
  filter_upwards [e.prod_mk e] with jk k y hy
  have l := mul_ne_zero_iff.mp hy
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨k.1 y.1 l.1,k.2 y.2 l.2⟩

#print axioms OSInsertion.double_localized
end OSInsertion

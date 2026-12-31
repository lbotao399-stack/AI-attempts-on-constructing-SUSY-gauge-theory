import ChargeLimit.EquationSegment

/-! A last link is parallel to the unique even coordinate of its tail.
A nondegenerate forward external square never uses such a link. -/

noncomputable section
open Paper Matrix MeasureTheory Complex
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Equation
variable {N : ℕ+} {r : Bool} {x : Lattice N} {i : Fin 4} {a : Fin 3}

lemma perpendicular (x y : Lattice N) (i j : Fin 4) (h : i ≠ j) :
    fineSite y + unitStep j ≠ fineSite x + unitStep i := by
  intro e
  have k := congrFun e i
  simp only [fineSite,unitStep,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne h,add_zero] at k
  have c := congrArg (ZMod.castHom
    (show 2 ∣ (N*2 : ℕ+).val from ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) k
  simp only [map_add,map_one,map_natCast] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)

lemma not_corner (e : Edge N) (y : Lattice N) (j : Fin 4) :
    (fineSite y,j) ≠ spot true e :=
  fun h => site_odd y e.1 e.2 (congrArg Prod.fst h.symm)

lemma not_cross (e : Edge N) (y : Lattice N) {j k : Fin 4} (h : j ≠ k) :
    (fineSite y + unitStep j,k) ≠ spot true e := by
  intro he
  have l : k = e.2 := congrArg Prod.snd he
  exact perpendicular e.1 y e.2 j (l ▸ h.symm) (congrArg Prod.fst he)

theorem square_fixed (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2))
    (y : Lattice N) (j k : Fin 4) :
    plaquette (turn true (spot true e) a t U) (fineSite y) j k =
      plaquette U (fineSite y) j k := by
  by_cases h : j = k
  · subst k; simp [plaquette]
  simp only [plaquette,untouched (not_corner e y _),untouched (not_cross e y h),
    untouched (not_cross e y (Ne.symm h))]

theorem incoming_fixed (e : Edge N) (a : Fin 3) (t : ℝ) (U : GaugeField (N*2))
    (y : Lattice N) (l : Paper.Field) :
    latticeField y (turn true (spot true e) a t U) l = latticeField y U l := by
  cases l
  · rfl
  simp only [latticeField,fieldStrength,square_fixed]

end ChargeLimit.Equation

import StressClaim

/-!
# The central spin rotation on the original smooth domain
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory
namespace LocalStress
variable {T : Theory}

/-- The smooth lift at the central rotation. Compare GoT.Lib.Labels, lo and lo_adj. -/
def turn (T : Theory) : Module.End ℂ T.U.smooth where
  toFun v := ⟨T.U.lor (-1) v, PoincareRep.lor_mem v.2 (-1)⟩
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

theorem twice (T : Theory) : turn T * turn T = 1 := by
  have s : (-1 : SL2) * (-1) = 1 := by ext; simp
  have e := congrArg T.U.lor s
  rw [map_mul, map_one] at e
  exact LinearMap.ext fun v => Subtype.ext (congrArg (fun p : T.H ≃ₗᵢ[ℂ] T.H => p v) e)

theorem parity_twice (V : T.L) : T.par (T.par V) = V := by
  rw [Theory.par, ← Module.End.mul_apply, ← map_mul]
  have : ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 := by ext <;> simp
  rw [this]; simp

theorem turn_adj (v w : T.U.smooth) :
    ⟪(turn T w : T.H), (v : T.H)⟫_ℂ = ⟪(w : T.H), (turn T v : T.H)⟫_ℂ := by
  have z := (T.U.lor (-1)).inner_map_map (w : T.H) (turn T v : T.H)
  change ⟪(turn T w : T.H), (turn T (turn T v) : T.H)⟫_ℂ = _ at z
  rw [← Module.End.mul_apply, twice, Module.End.one_apply] at z
  exact z

theorem turn_fix (x : E4) : lorentz (-1) x = x := by
  have h : Function.Injective mink := by
    intro v w e
    have a := congrFun (congrFun e 0) 0
    have b := congrFun (congrFun e 0) 1
    have c := congrFun (congrFun e 1) 1
    simp [mink, pauli, Fin.sum_univ_four, Complex.ext_iff] at a b c
    ext i
    fin_cases i <;> simp <;> linarith
  apply h
  rw [mink_lorentz]
  simp

theorem turn_field (s : Seed T) (V : T.L) (h : Test) :
    turn T * T.field V h = T.field (T.par V) h * turn T := by
  have c : (-1 : SL2).1 = ((-1 : SL2).1).map conj := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact LinearMap.ext fun v =>
    Subtype.ext (s.field_lor V (-1) (-1) h h c (fun x => by rw [turn_fix]) v)

#print axioms LocalStress.turn
#print axioms LocalStress.twice
#print axioms LocalStress.parity_twice
#print axioms LocalStress.turn_adj
#print axioms LocalStress.turn_fix
#print axioms LocalStress.turn_field
end LocalStress

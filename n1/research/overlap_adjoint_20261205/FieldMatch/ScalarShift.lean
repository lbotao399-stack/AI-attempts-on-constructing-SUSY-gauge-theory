import XuGap.CollisionDescent

/-!
# Constant shifts before taking the differentiated collision

The shifted word is auxiliary. Every original direction, charge, Wilson
coefficient and primitive used in the differentiated identity stays fixed.
-/
noncomputable section
open Filter Topology MeasureTheory
namespace XuGap
namespace EnergyUnits

variable {I V : Type*} [AddCommGroup V] [Module ℂ V] {P : Separated I V}

def add_scalar (Φ : AngularWord P Unit) (c : ℂ) (e : V) : AngularWord P Unit where
  n := Φ.n + 1
  c := Fin.cons (fun _ => c) Φ.c
  field _ := Fin.cons e (Φ.field ())
  test _ i t := Φ.test () i t + c • P.eval i e
  rem _ i := by
    apply (Φ.rem () i).congr'
    filter_upwards with t
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    abel

theorem add_scalar_part (Φ : AngularWord P Unit) (F : FinitePart) (c : ℂ) (e : V) :
    (add_scalar Φ c e).part F () = Φ.part F () + c • e := by
  simp only [AngularWord.part, add_scalar, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    F.limit (tendsto_const_nhds (x := c) (f := (atTop : Filter ℝ))), add_comm]

variable {Ω A B Z E T W J : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  [AddCommGroup Z] [Module ℂ Z]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  {D : AngularExpansion Ω A B} {S : DottedSpin V Z}
  {R : RotationFields V} {A' : RotationTests T} {φ : T →ₗ[ℂ] V →ₗ[ℂ] W} {z : Z}
  {K : UnitGradient D S P E} {F : FinitePart} {g : DottedFrame S z R.q}
  {u : Fin 2 → ℂ} {L : PointBoost R.q} {shell : RotationShell R A' φ J}
  (C : CollisionDescent K F g u L shell)

theorem shift_difference (η : ℂ) :
    (add_scalar C.Φ (η-C.ξ) C.one).part F () - η • C.one =
      C.Φ.part F () - C.ξ • C.one := by
  rw [add_scalar_part, sub_smul]
  abel

def shift_collision (η : ℂ) : CollisionDescent K F g u L shell where
  Φ := add_scalar C.Φ (η-C.ξ) C.one
  ξ := η
  U := C.U
  one := C.one
  scalar := (shift_difference C η).trans C.scalar
  target := by rw [shift_difference, C.target]
  invariant := by rw [shift_difference, C.invariant]
  Q := C.Q
  L := C.L
  move_q := C.move_q
  move_p := C.move_p
  descent i j := by
    filter_upwards [C.descent i j] with t h
    change (C.U i).test () (C.Q j) t = C.Φ.test () (C.L i j) t + (η-C.ξ) • P.eval (C.L i j) C.one
    rw [h, ← C.move_p, C.constant, map_zero, smul_zero, add_zero]
  constant := C.constant
  t := C.t
  nonzero := C.nonzero
  spin_U := C.spin_U
  spin_Y := C.spin_Y
  weight_U := C.weight_U
  odd_U := C.odd_U
  weight_Y := C.weight_Y
  odd_Y := C.odd_Y
  derivative := C.derivative
  even_p := C.even_p

theorem shift_primitive (η : ℂ) : (shift_collision C η).primitive = C.primitive := rfl

#print axioms XuGap.EnergyUnits.add_scalar_part
#print axioms XuGap.EnergyUnits.shift_difference
#print axioms XuGap.EnergyUnits.shift_primitive
end EnergyUnits
end XuGap

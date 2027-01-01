import FrameRotations.Tori

/-! A two-dimensional polynomial action with two noncommuting elements. It will test the number of rotations for a fixed coordinate sequence. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

abbrev Plane := Fin 2 → ℂ

def defining : G →* Module.End ℂ Plane where
  toFun g := Matrix.toLin' g.1.1
  map_one' := by change Matrix.toLin' (1 : M2) = LinearMap.id; exact Matrix.toLin'_one
  map_mul' g h := Matrix.toLin'_mul g.1.1 h.1.1

theorem defining_pol : PolRep defining := by
  intro v l
  let b := Pi.basisFun ℂ (Fin 2)
  have e (g : G) : l (defining g v) = ∑ i, (∑ j, g.1.1 i j * v j) * l (b i) := by
    conv_lhs => rw [← b.sum_repr (defining g v)]
    simp only [b,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul]
    rfl
  simp only [e]
  apply Pol.sum
  intro i
  refine (Pol.sum _ fun j => Pol.mul ?_ (Pol.const (v j))).mul (Pol.const _)
  exact ⟨.X (true,i,j),fun g => by simp [entries]⟩

theorem noncommuting : ∃ u v : G, ¬Commute (defining u) (defining v) := by
  refine ⟨(Sl2.up 1,1),(Sl2.lo 1,1),?_⟩
  intro h
  have e := h.eq
  rw [← map_mul,← map_mul] at e
  have b := Matrix.toLin'.injective e
  have p := congrArg (fun m : M2 => m 0 0) b
  simp [Sl2.up,Sl2.lo,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,
    Fin.sum_univ_two] at p

end FrameRotations

#print axioms FrameRotations.defining_pol
#print axioms FrameRotations.noncommuting

import XuGap.DirectionRead

/-!
# The actual even two-form on the displacement
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {G : Superalgebra D} {F : PointMultiplet G V τ}

variable (F : PointMultiplet G V τ)

/-- In the first slot take the displacement, in the second the null direction. -/
def PointMultiplet.movingPrimitive (w : Momentum) (u z : WeylPair) (B : V) :=
  spinEval u (fun k => directionRead w (fun i =>
    F.curlPart (conj u) z B i.1 k (spinUnit i.2)))

theorem PointMultiplet.mixed_even (y : WeylPair) (i k : Fin 2) :
    SingleParity F false (F.mixedAt y i k) := by
  have j (l : Fin 2) : SingleParity F false (F.rightHook.j l y) :=
    ((F.current_parity l 0).scale (y 0)).add ((F.current_parity l 1).scale (y 1))
  have r : SingleParity F true (F.polarA y k y) :=
    ((((j k).bar 0).scale (y 0)).add (((j k).bar 1).scale (y 1))).scale _
  have d : SingleParity F false (F.rightHook.p k y (F.rightHook.j i y)) :=
    (((j i).deriv k 0).scale (y 0)).add (((j i).deriv k 1).scale (y 1))
  have q : SingleParity F false (F.Q i (F.polarA y k y)) := r.Q i
  intro t
  rw [mixedAt,map_sub,map_smul,map_smul,q t,d t,smul_zero,smul_zero,sub_zero]

variable {F} {u y z : WeylPair} {B : V} (a : SpecialCurl F y z B)

include a in
theorem SpecialCurl.part_even (i k : Fin 2) (t : WeylPair) :
    SingleParity F false (F.curlPart y z B i k t) := by
  have e : SingleParity F false (if i = k then 0 else if i = 1 then B else -B) := by
    intro f
    split_ifs <;> simp only [map_zero,map_neg,a.even f,neg_zero]
  exact (e.scale _).add ((F.mixed_even y i k).scale _)

theorem SpecialCurl.primitive_even (c : SpecialCurl F (conj u) z B) (w : Momentum) :
    SingleParity F false (F.movingPrimitive w u z B) := by
  have e (k : Fin 2) : SingleParity F false (directionRead w (fun i =>
      F.curlPart (conj u) z B i.1 k (spinUnit i.2))) := by
    intro f
    rw [directionRead_map]
    have t (i : SpinSlot) :
        F.smear f (!false) (F.curlPart (conj u) z B i.1 k (spinUnit i.2)) = 0 :=
      c.part_even _ _ _ f
    simp only [t,directionRead_zero]
  exact ((e 0).scale _).add ((e 1).scale _)

#print axioms XuGap.PointMultiplet.mixed_even
#print axioms XuGap.SpecialCurl.part_even
#print axioms XuGap.SpecialCurl.primitive_even

end XuGap

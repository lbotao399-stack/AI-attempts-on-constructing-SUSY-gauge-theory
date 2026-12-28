import XuGap.LowDeriv
import XuGap.InnerRadial

/-!
# Deriving the moving powers from the axial vector and the exceptional primitive
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable (j : ∀ i k, LowComponent C false (F.J i k) 2)

include j in
theorem LowComponent.axial (i : Fin 2) (z : WeylPair) :
    LowComponent C false (F.rightHook.j i z) 2 :=
  LowComponent.spin (j i) z

include j in
theorem LowComponent.polarA (i : Fin 2) (y z : WeylPair) :
    LowComponent C true (F.polarA y i z) (5/2) := by
  have h := ((LowComponent.axial j i z).polarCharge y).scale (-1/(2*F.cX))
  rw [show (2:ℝ)+1/2=5/2 by norm_num] at h
  exact h

include j in
theorem LowComponent.ray (u : WeylPair) :
    LowComponent C true (F.rayCurrent u) (5/2) := by
  rw [F.ray_read]
  exact LowComponent.spin (fun k => LowComponent.polarA j k _ _) _

include j in
theorem LowComponent.velocity (w : Momentum) (y : WeylPair) :
    LowComponent C true (F.oneForm w y) (5/2) := by
  rw [F.oneForm_read]
  exact LowComponent.read (fun k => LowComponent.polarA j k.1 _ _) _

include j in
theorem LowComponent.mixedAt (y : WeylPair) (i k : Fin 2) :
    LowComponent C false (F.mixedAt y i k) 3 := by
  have h := (LowComponent.polarA j k y y).Q i
  have d := (LowComponent.axial j i y).polarD k y
  rw [show (5:ℝ)/2+1/2=3 by norm_num] at h
  rw [show (2:ℝ)+1=3 by norm_num] at d
  exact (h.scale _).sub (d.scale _)

variable {B : V} (b : LowComponent C false B 3)

include j b in
theorem LowComponent.curlPart (y z : WeylPair) (i k : Fin 2) (t : WeylPair) :
    LowComponent C false (F.curlPart y z B i k t) 3 := by
  have h : LowComponent C false (if i = k then 0 else if i = 1 then B else -B) 3 := by
    split_ifs
    · simpa using b.scale 0
    · exact b
    · simpa using b.scale (-1)
  exact (h.scale _).add ((LowComponent.mixedAt j y i k).scale _)

include j b in
theorem LowComponent.primitive (w : Momentum) (u z : WeylPair) :
    LowComponent C false (F.movingPrimitive w u z B) 3 :=
  LowComponent.spin (fun k => LowComponent.read
    (fun i => LowComponent.curlPart j b _ _ i.1 k _) _) _

include j b in
theorem LowComponent.line {f : V} (a : LowComponent C false f 2)
    (w : Momentum) (u z : WeylPair) :
    LowLine C f (F.rayCurrent u) (F.oneForm w (conj u)) (F.movingPrimitive w u z B) :=
  ⟨a,LowComponent.ray j _,LowComponent.velocity j _ _,LowComponent.primitive j b _ _ _⟩

#print axioms XuGap.LowComponent.axial
#print axioms XuGap.LowComponent.polarA
#print axioms XuGap.LowComponent.ray
#print axioms XuGap.LowComponent.velocity
#print axioms XuGap.LowComponent.mixedAt
#print axioms XuGap.LowComponent.curlPart
#print axioms XuGap.LowComponent.primitive
#print axioms XuGap.LowComponent.line

end XuGap

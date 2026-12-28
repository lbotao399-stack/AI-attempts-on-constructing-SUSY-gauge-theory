import XuGap.SpecialSlot

/-!
# The mixed derivative identity on a physical spacelike velocity

Contract the first slot with the Pauli coefficients of the velocity
and the retained slot with the normalized null spinor. The charge
and null derivative act on the resulting point fields.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}


variable {C} {p : Bool} {s f : V} {j : ℝ} {u v : WeylPair}
  {T : SpinFrame Z u v} {m n : ℕ}

variable {l b : V} {z : WeylPair}
variable {d t y' : WeylPair} (a : ScalarSource C s l)

def HookFrame.nullP (R : HookFrame V) (u : WeylPair) :=
  spinEval u (fun i => R.p i (conj u))

theorem HookFrame.nullP_apply (R : HookFrame V) (u : WeylPair) (v : V) :
    R.nullP u v = R.direction v u (conj u) := (R.polar_direction v u _).symm

def PointMultiplet.columnB (F : PointMultiplet Z.fields.susy V τ)
    (u z : WeylPair) (b : V) (i j : Fin 2) :=
  spinEval u (F.slotB (conj u) z b i (spinUnit j))

def PointMultiplet.velocityB (F : PointMultiplet Z.fields.susy V τ)
    (u z : WeylPair) (b : V) (w : Momentum) :=
  ∑ j, (w j:ℂ) • pauliRead j (fun x => F.columnB u z b x.1 x.2)

include a in
theorem ScalarSource.curl_column (h : dottedDet (conj u) z = 1)
    (g : F.Special (conj u) z b) (i j : Fin 2) :
    F.deriv i j (F.rayCurrent u) =
      F.rightHook.nullP u (F.slotA (conj u) i (spinUnit j)) +
        F.rightHook.q z (F.columnB u z b i j) := by
  have H (k : Fin 2) := a.curl_slot h g i (spinUnit j) k
  simp only [HookFrame.p_unit] at H
  change F.rightHook.d i j _ = _
  rw [F.slot_ray]
  simp only [HookFrame.nullP,PointMultiplet.columnB,spinEval,
    LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul]
  linear_combination (norm := module) u 0 • H 0 + u 1 • H 1

theorem pauliRead_add (i : Fin 4) (f k : SpinSlot → V) :
    pauliRead i (fun x => f x + k x) = pauliRead i f + pauliRead i k := by
  unfold pauliRead
  split_ifs <;> module

include a in
theorem ScalarSource.velocity_curl (h : dottedDet (conj u) z = 1)
    (g : F.Special (conj u) z b) (w : Momentum) :
    F.vector w (F.rayCurrent u) =
      F.rightHook.direction (F.oneForm w (conj u)) u (conj u) +
        F.rightHook.q z (F.velocityB u z b w) := by
  rw [← F.rightHook.nullP_apply,F.one_slot,PointMultiplet.velocityB,
    PointMultiplet.vector,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [a.curl_column h g,pauliRead_add,map_smul,pauliRead_map,smul_add]

#print axioms XuGap.HookFrame.nullP_apply
#print axioms XuGap.ScalarSource.curl_column
#print axioms XuGap.pauliRead_add
#print axioms XuGap.ScalarSource.velocity_curl

end XuGap

import XuGap.DottedDerivative

/-!
# Only the retained special curl requires a further local identity

For a general displacement decompose its dotted column in the
oriented frame. The component along the complement uses the mixed
primitive. The antisymmetric component on the retained column uses
the special primitive of section 4.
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

def PointMultiplet.Special (F : PointMultiplet Z.fields.susy V τ)
    (d z : WeylPair) (b : V) :=
  F.rightHook.p 1 d (F.slotA d 0 d) - F.rightHook.p 0 d (F.slotA d 1 d) =
    F.rightHook.q z b

def altEntry (b : V) (i k : Fin 2) :=
  if i = k then 0 else if i = 1 then b else -b

theorem PointMultiplet.Special.alt (h : F.Special d z b) (i k : Fin 2) :
    F.rightHook.p i d (F.slotA d k d) - F.rightHook.p k d (F.slotA d i d) =
      F.rightHook.q z (altEntry b i k) := by
  unfold PointMultiplet.Special at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
    rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp [altEntry,← h]

def PointMultiplet.slotB (F : PointMultiplet Z.fields.susy V τ) (d z : WeylPair)
    (b : V) (i : Fin 2) (y : WeylPair) (k : Fin 2) :=
  dottedDet y z • altEntry b i k + dottedDet d y • F.mixedB d i k

def PointMultiplet.slotDifference (F : PointMultiplet Z.fields.susy V τ)
    (d : WeylPair) (i k : Fin 2) : WeylPair →ₗ[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) (F.slotA d k d)).comp (spinColumn (F.deriv i)) -
    (F.rightHook.p k d).comp (F.c₁ • (F.rightHook.q d).comp (spinColumn (F.J i)))

theorem PointMultiplet.difference_apply (F : PointMultiplet Z.fields.susy V τ)
    (d : WeylPair) (i k : Fin 2) (y : WeylPair) :
    F.slotDifference d i k y =
      F.rightHook.p i y (F.slotA d k d) - F.rightHook.p k d (F.slotA d i y) := rfl

include a in
theorem ScalarSource.curl_slot (h : dottedDet d z = 1) (g : F.Special d z b)
    (i : Fin 2) (y : WeylPair) (k : Fin 2) :
    F.rightHook.p i y (F.slotA d k d) - F.rightHook.p k d (F.slotA d i y) =
      F.rightHook.q z (F.slotB d z b i y k) := by
  rw [← F.difference_apply]
  conv_lhs => rw [dotted_resolution h y]
  rw [map_add,map_smul,map_smul,F.difference_apply,F.difference_apply,g.alt,
    a.mixed_slot h,PointMultiplet.slotB,map_add,map_smul,map_smul]

#print axioms XuGap.PointMultiplet.Special.alt
#print axioms XuGap.PointMultiplet.difference_apply
#print axioms XuGap.ScalarSource.curl_slot

end XuGap

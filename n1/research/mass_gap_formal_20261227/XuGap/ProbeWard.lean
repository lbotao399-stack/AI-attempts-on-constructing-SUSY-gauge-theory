import XuGap.SphereLaw
import XuGap.CurrentFrame

/-!
# Charge and center translation on arbitrary separated two-site tests

The transfers act on external insertion strings. Their laws hold on
single local fields and on separated pairs on small Euclidean spheres.
No collision or displacement equation is assumed.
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

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {u v z d t : WeylPair}
  {s l a b f : V} {w : Momentum} {g : Λ} {p : Bool} {n : ℕ}
variable {R : PointLorentz C B} (r : RestAxes B u)
variable {I : Type} {P₀ : Separated I V} {P : PointParity R}
  {ρ : SphereLaw} {φ : AngleTest} {L : I → ℝ → SpherePair V}

structure ProbeTransfer (P₀ : Separated I V) (L : I → ℝ → SpherePair V)
    (op sign : Module.End ℂ V) where
  move : I → I
  one : ∀ i v, P₀.eval i (op v) = P₀.eval (move i) v
  pair : ∀ i, ∀ᶠ t in atTop, ∀ v w, L (move i) t v w =
    L i t (op v) w + L i t (sign v) (op w)

structure ProbeWard (P : PointParity R) (P₀ : Separated I V)
    (L : I → ℝ → SpherePair V) where
  charge : ∀ z, ProbeTransfer P₀ L (F.rightHook.q z) P.sign
  translation : ∀ i d, ProbeTransfer P₀ L (F.rightHook.p i d) 1
  light : ∀ u, ProbeTransfer P₀ L (F.nullD u) 1

variable (ρ) (φ) {q g₀ : Module.End ℂ V}

theorem ProbeTransfer.tested (a : ProbeTransfer P₀ L q g₀) (i : I) :
    ∀ᶠ t in atTop, ∀ v w, ρ.pair φ (L (a.move i) t) v w =
      pairCharge (ρ.pair φ (L i t)) g₀ q v w := by
  filter_upwards [a.pair i] with t ht
  intro v w
  simp only [SphereLaw.pair_apply,ht,map_add,pairCharge]

theorem ProbeTransfer.center (a : ProbeTransfer P₀ L q 1) (i : I) :
    ∀ᶠ t in atTop, ∀ v w, ρ.pair φ (L (a.move i) t) v w =
      pairCenter (ρ.pair φ (L i t)) q v w := a.tested ρ φ i

#print axioms XuGap.ProbeTransfer.tested
#print axioms XuGap.ProbeTransfer.center

end XuGap

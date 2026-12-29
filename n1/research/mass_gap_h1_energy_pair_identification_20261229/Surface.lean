import EnergyPair.Remainder
import XuGap.SurfaceRemainders

/-!
# Recover all three original surface remainders

Only the field pairs used by the surface theorem are requested. The two
orders use the same Wilson table, with the same angular evaluation as in
the target. The spacetime orientation is never reversed to exchange labels.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.EnergyPair

set_option maxHeartbeats 700000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H}

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    (C : MultipletChart Z F)

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : AngleModes ρ G E) (O : WilsonTable E V)
    {s v a b : V} {ω : UnitSphere₃}

/-- Both label orders, evaluated at the same ordered sites and direction. -/
def bothOrders (C : MultipletChart Z F) (A : AngleModes ρ G E) (O : WilsonTable E V)
    (ω : UnitSphere₃) (s v : V) : Prop :=
  raySource C (halfSite ω) v s (O.value v s (1,A.eval ω)) ∧
  raySource C (halfSite ω) s v (O.value s v (1,A.eval ω))

theorem gradient (w : bothOrders C A O ω s v) :
    CutRemainder C (C.logN (halfSite ω) s v) (O.gradientAt A ω s v) :=
  radius C (minus C (estimate C w.1) (estimate C w.2))

theorem current (w : bothOrders C A O ω s a) :
    CutRemainder C (C.logCurrent (halfSite ω) s a) (O.rayValue A ω s a) :=
  plus C (estimate C w.1) (estimate C w.2)

theorem curl (w : bothOrders C A O ω s b) (z : bothOrders C A O ω a v) :
    CutRemainder C (C.logM (halfSite ω) s a v b) (O.curlAt A ω s a v b) := by
  have h := plus C (gradient C A O w) (radius C (current C A O z))
  have e : C.logM (halfSite ω) s a v b =
      fun c t => C.logN (halfSite ω) s b c t +
        (Real.exp t : ℂ) • C.logCurrent (halfSite ω) a v c t := by
    funext c t
    rw [MultipletChart.logM,MultipletChart.lineM,smul_add]
    rfl
  rw [e]
  exact h

variable {C} [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    (Y : SpecialTensor R)

structure SurfaceSource (Y : SpecialTensor R) (A : AngleModes ρ G E) (O : WilsonTable E V)
    (s : V) : Prop where
  local_c : O.integrable
  oneForm : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ i : Fin 2,
    bothOrders C A O ω s (F.oneForm (spaceVector (halfSite ω)) (spinUnit i))
  ray : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    bothOrders C A O ω s (F.rayCurrent u)
  primitive : ∀ ω : UnitSphere₃, ω.val 0 = 0 → ∀ u, spinRay u 0 = 1 → ⟪ω.val,spinRay u⟫_ℝ = 0 →
    bothOrders C A O ω s (Y.primitive u (halfSite ω)) ∧
    bothOrders C A O ω (F.rayCurrent u) (F.oneForm (spaceVector (halfSite ω)) (conj u))

theorem surface (w : SurfaceSource Y A O s) : SurfaceRemainders Y A O s where
  local_c := w.local_c
  gradient ω hw i := gradient C A O (w.oneForm ω hw i)
  current ω hw u hu hp := current C A O (w.ray ω hw u hu hp)
  curl ω hw u hu hp :=
    curl C A O (w.primitive ω hw u hu hp).1 (w.primitive ω hw u hu hp).2

#print axioms XuGap.EnergyPair.bothOrders
#print axioms XuGap.EnergyPair.gradient
#print axioms XuGap.EnergyPair.current
#print axioms XuGap.EnergyPair.curl
#print axioms XuGap.EnergyPair.SurfaceSource
#print axioms XuGap.EnergyPair.surface

end XuGap.EnergyPair

import LocalBounds.ShellSeries
import LocalBounds.ShellWard
import LocalBounds.ShellCartan
/-! Reconstruct RotationShell from point readings, the two
insertion pair, the unreduced stress Ward identity, and Wilson
coefficients. The physical and shell charge have the same origin. -/
noncomputable section
open Filter Topology Set TensorProduct
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups TensorProduct
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {U V W I : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {R : RotationFields V} {F : RotationTests U} {A : SL2 →* (V ≃ₗ[ℂ] V)}

variable {L : shellReadings U V I} {P : Separated I V} {move : I → I} {κ : ℂ}

def Compose.stressRotation (R : RotationFields V) (F : RotationTests U)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (P : Separated I V) (L : shellReadings U V I) (κ : ℂ) : Prop :=
  ∀ O j, ∀ᶠ n in atTop, R.flux F (L n) O j =
    κ * leftPart (fun u => P.eval j (A (complexAxis u) O))

def Compose.measuredShell (poly : tensorOrbits A)
    (point : ∀ j x, P.eval j (R.q x) = P.eval (move j) x)
    (parts : shellByParts R F L)
    (ward : pairWard R (A spinCenter).toLinearMap move L)
    (series : shellSeries P L) (nonzero : κ ≠ 0)
    (stress : stressRotation R F A P L κ)
    (qd : ∀ i x, R.q (R.d i x) = R.d i (R.q x))
    (gp : ∀ i x, A spinCenter (R.p i x) = R.p i (A spinCenter x))
    (gd : ∀ i x, A spinCenter (R.d i x) = R.d i (A spinCenter x)) :
    RotationShell R F (shellPair R F) I where
  qShell := shellOperation R F R.q R.qp qd
  sign := shellOperation R F (A spinCenter).toLinearMap gp gd
  rotation := shellCartan poly
  c := κ
  hc := nonzero
  hq _ _ := rfl
  hp := shell_p R F
  hd := shell_d R F
  eval := LinearMap.pi P.eval
  separates := by
    intro x y e
    exact P.detects fun j => congrFun e j
  probe := shellProbe R F L
  move := move
  pointWard x j := point j x
  shellWard := shell_ward_all parts ward qd gp gd
  rotationWard := by
    intro O j
    filter_upwards [shell_probe_flux parts O j,stress O j] with n a b
    change _ = P.eval j (κ • shellCartan poly O)
    rw [a,b,map_smul,smul_eq_mul,shell_cartan]
  wilson := shell_series_all parts series

theorem Compose.measured_axis (poly : tensorOrbits A)
    (point : ∀ j x, P.eval j (R.q x) = P.eval (move j) x)
    (parts : shellByParts R F L)
    (ward : pairWard R (A spinCenter).toLinearMap move L)
    (series : shellSeries P L) (nonzero : κ ≠ 0)
    (stress : stressRotation R F A P L κ)
    (qd : ∀ i x, R.q (R.d i x) = R.d i (R.q x))
    (gp : ∀ i x, A spinCenter (R.p i x) = R.p i (A spinCenter x))
    (gd : ∀ i x, A spinCenter (R.d i x) = R.d i (A spinCenter x)) :
    shellAxis A (measuredShell poly point parts ward series nonzero stress qd gp gd) :=
  fun x j => shell_cartan poly x (P.eval j)

theorem Compose.measured_exact (poly : tensorOrbits A)
    (point : ∀ j x, P.eval j (R.q x) = P.eval (move j) x)
    (parts : shellByParts R F L)
    (ward : pairWard R (A spinCenter).toLinearMap move L)
    (series : shellSeries P L) (nonzero : κ ≠ 0)
    (stress : stressRotation R F A P L κ)
    (qd : ∀ i x, R.q (R.d i x) = R.d i (R.q x))
    (gp : ∀ i x, A spinCenter (R.p i x) = R.p i (A spinCenter x))
    (gd : ∀ i x, A spinCenter (R.d i x) = R.d i (A spinCenter x))
    (O : V) (closed : R.q O = 0) : ∃ y, R.q y = shellCartan poly O :=
  (measuredShell poly point parts ward series nonzero stress qd gp gd).point_rotation O closed

#print axioms XuGap.Compose.measured_axis
#print axioms XuGap.Compose.measured_exact
end XuGap

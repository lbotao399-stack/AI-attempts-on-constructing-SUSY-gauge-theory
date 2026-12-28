import LocalBounds.RelationLines
import LocalBounds.ShellRead
import LocalBounds.ShellParity
/-! One set of separated spectators and one charge move is used
for both the rotation shell and the mean descent on a given ray. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
open scoped Matrix MatrixGroups
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {e : ℝ}
    {g : Generators m} {Λ : Type*} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointFamily m Λ} {q : Charges g F.grade} {ℓ : Fin 4 → Λ}
    {z : UniformGradient.Z} {w : Momentum} {v : ℂ}
    {M : PointMultiplet q.physical V τ} {R : SU2 →* (V ≃ₗ[ℂ] V)}
    {encode : Hook.S → τ} {read : ℝ → V →ₗ[ℂ] Op H}
variable {i : Λ} {x : V} {B : BoostCover.Tensor 4 0 →ₗ[ℂ] V}

    {label : Bool → V → Λ} {a one : V} {L : Finset UniformGradient.Chart}
    {A : SL2 →* (V ≃ₗ[ℂ] V)} {T : SL2 → H ≃ₗᵢ[ℂ] H}
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
variable {n : ℕ} {d₀ : Fin n → ℝ → ℂ} {X : Fin n → firstForm V}

variable {Ω E₀ E₁ I W U J : Type} [MeasurableSpace Ω]
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [FiniteDimensional ℂ E₁]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {D₀ : AngularExpansion Ω E₀ E₁} {P : Separated I V} {S : DottedSpin V Z}
    {K : UnitGradient D₀ S P (Op H)} {fp : FinitePart}
    {R₀ : RotationFields V} {β : PointBoost R₀.q}
    {A' : RotationTests U} {φ : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {shell : RotationShell R₀ A' φ J} {d : DottedFrame S z R₀.q}

variable {Φ : AngularWord P Unit} {Y : Z → Fin 2 → I → ℝ → ℂ}

def Compose.shellRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A))
    (D₀ : AngularExpansion Ω E₀ E₁) (w₀ : Ω) (N : AngularWord P (E₁ × Z)) (Φ : AngularWord P Unit)
    (err : meanRemainder P d₀ X Y) (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (tests : RotationTests U)
    (readings : shellReadings U V I) (κ : ℂ)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (G : AngularMotion D₀ N z (R₀.along (rayColumn z)) R₀.q)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    shellByParts R₀ tests readings ∧ pairWard R₀ (A spinCenter).toLinearMap Q readings ∧
    shellSeries P readings ∧ κ ≠ 0 ∧ stressRotation R₀ tests A P readings κ ∧
    (∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b) ∧
    (∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b) ∧
    (∀ i j, Y z i (Q j) =ᶠ[atTop] Φ.test () (L₀ i j)) ∧
    fieldStabilizer A G w₀ ∧
    bandRemainder s zero_lt_one (rawU q ℓ v w)
      (fun t => sampleForm F label (localExpansion (meanWords err z) G.U (rayColumn z) (D₀.ev w₀) t)) ∧
    integerRestored s (rawM q ℓ v w) m₀ B₀.field

def Compose.shellLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (P : Separated I V)
    (w₀ : Ω) (N : AngularWord P (E₁ × Z)) (fp : FinitePart)
    (Φ : AngularWord P Unit) (n : ℕ) (d₀ : Fin n → ℝ → ℂ) (X : Fin n → firstForm V)
    (Y : Z → Fin 2 → I → ℝ → ℂ) (err : meanRemainder P d₀ X Y),
    (∀ r, A r (Φ.part fp () - v^2 • one) = Φ.part fp () - v^2 • one) ∧
    (∃ ψ, M.bar 1 ψ = Φ.part fp () - v^2 • one) ∧
    (∀ j, firstTensor A (X j)) ∧ angularBasis N ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, shellRay M A label a one v rot D₀ w₀ N Φ err hz.1 w

omit [FiniteDimensional ℂ E₀] in
theorem Compose.shell_window (c : chargeColumns M A) (poly : tensorOrbits A)
    {rot : pointRotations M (restrictSpin A)} {w₀ : Ω} {N : AngularWord P (E₁ × Z)}
    {err : meanRemainder P d₀ X Y} {hz : direction z 0 = 1}
    (ray : shellRay M A label a one v rot D₀ w₀ N Φ err hz w) :
    windowRay M A label a one v rot D₀ w₀ N Φ err hz w := by
  obtain ⟨U,_,_,tests,readings,κ,Q,L₀,G,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    first,stable,shared,radial⟩ := ray
  let R₀ := rotatedFields rot (axis_companion hz)
  let S := measuredShell poly (R:=R₀) (P:=P) (move:=Q) mq parts ward series nz stress
    (rotated_qd rot (axis_companion hz)) (center_pz c z) (center_pz c (perp z))
  exact ⟨U,shellTensor R₀ tests,I,inferInstance,inferInstance,inferInstance,inferInstance,
    tests,shellPair R₀ tests,S,Q,L₀,G,B₀,m₀,measured_axis poly (R:=R₀) (P:=P) (move:=Q)
      mq parts ward series nz stress (rotated_qd rot (axis_companion hz))
      (center_pz c z) (center_pz c (perp z)),mq,mp,first,stable,shared,radial⟩

theorem Compose.shell_relation (c : chargeColumns M A) (poly : tensorOrbits A)
    {rot : pointRotations M (restrictSpin A)} (raw : shellLines M A label a one v rot) :
    relationLines M A label a one v rot := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,fixed,pre,law,
    lin,basis,all⟩ := raw w hw hu
  exact ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,P,w₀,N,fp,Φ,n,d₀,X,Y,err,fixed,pre,law,lin,basis,
    fun z hz => shell_window c poly (all z hz)⟩

#print axioms XuGap.Compose.shell_window
#print axioms XuGap.Compose.shell_relation
end XuGap

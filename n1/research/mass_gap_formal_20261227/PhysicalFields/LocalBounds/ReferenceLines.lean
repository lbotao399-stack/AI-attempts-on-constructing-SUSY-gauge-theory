import LocalBounds.MatrixLines
import LocalBounds.ReferenceDescent
/-! Common reference data are chosen before the spin direction.
In each frame only unprojected matrix elements, probe transpositions,
and shell and angular-motion measurements remain. -/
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

def Compose.fieldStabilizer (A : SL2 →* (V ≃ₗ[ℂ] V))
    {N : AngularWord P (E₁ × Z)} {p₀ q₀ : Module.End ℂ V}
    (G : AngularMotion D₀ N z p₀ q₀) (w₀ : Ω) : Prop :=
  (∀ b k, A spinCenter (G.M.field b k) = G.M.field b k) ∧
  ∀ t, ∃ (L : Module.End ℂ E₁) (B B' : Module.End ℂ E₀),
    (∀ b, D₀.d (L b) = B (D₀.d b)) ∧
    (∀ b, D₀.d (LinearMap.adjoint L b) = B' (D₀.d b)) ∧ B (D₀.ev w₀) = D₀.ev w₀ ∧
    ∀ b k, A (labBoost z t) (G.M.field b k) = (Real.exp (t*2) : ℂ) • G.M.field (L b) k

def Compose.referenceRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A))
    (K : UnitGradient D₀ S P (Op H)) (Φ : AngularWord P Unit)
    (err : meanRemainder P d₀ X Y) (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (U W J : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : AddCommGroup W) (_ : Module ℂ W)
    (A' : RotationTests U) (φ : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (shell : RotationShell R₀ A' φ J)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (G : AngularMotion D₀ K.N z (R₀.along (rayColumn z)) R₀.q)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    shellAxis A shell ∧
    (∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b) ∧
    (∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b) ∧
    (∀ i j, Y z i (Q j) =ᶠ[atTop] Φ.test () (L₀ i j)) ∧
    fieldStabilizer A G K.w ∧
    commonTail F label (rawU q ℓ v w)
      (localExpansion (meanWords err z) G.U (rayColumn z) (D₀.ev K.w)) ∧
    radialForms s (rawM q ℓ v w) m₀ B₀

def Compose.referenceLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z) (P : Separated I V)
    (K : UnitGradient D₀ S P (Op H)) (fp : FinitePart) (n₀ : ℕ)
    (Φ : AngularWord P Unit) (n : ℕ) (d₀ : Fin n → ℝ → ℂ) (X : Fin n → firstForm V)
    (Y : Z → Fin 2 → I → ℝ → ℂ) (err : meanRemainder P d₀ X Y),
    referenceComponents M A S K.v ∧ (∀ j, firstTensor A (X j)) ∧
    (∀ j, fp.value (Φ.test () j) - v^2 * P.eval j one = P.eval j (S.q K.v)) ∧
    S.target (S.q K.v) = S.q K.v ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      radialForms s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w) n₀ (K.ray u)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, referenceRay M A label a one v rot K Φ err hz.1 w

theorem Compose.reference_matrix (c : chargeColumns M A) (poly : tensorOrbits A)
    (stationary : ∀ i j, M.deriv i j one = 0)
    {rot : pointRotations M (restrictSpin A)}
    (lines : referenceLines M A label a one v rot) : matrixLines M A label a one v := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,K,fp,n₀,Φ,n,d₀,X,Y,err,ref,law,scalar,target,
    basis,all⟩ := lines w hw hu
  refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,S,P,K,fp,n₀,reference_dotted ref,basis,?_⟩
  intro z hz
  obtain ⟨U,W,J,_,_,_,_,A',φ,shell,Q,L₀,G,B₀,m₀,cartan,mq,mp,first,stable,shared,radial⟩ :=
    all z hz
  let C := referenceDescent K fp c poly rot hz.1 ref err law scalar target stationary shell
    cartan Q L₀ mq mp first
  exact ⟨U,W,J,inferInstance,inferInstance,inferInstance,inferInstance,
    rotatedFields rot (axis_companion hz.1),fieldBoost c poly hz.1,A',φ,shell,
    referenceFrame c ref hz.1,C,G,B₀,m₀,rfl,rfl,rotated_slots rot _,boost_axes c poly hz.1,
    ⟨(spinTurn z (axis_companion hz.1)).val,fun _ => rfl⟩,stable,shared,radial⟩

#print axioms XuGap.Compose.reference_matrix
end XuGap

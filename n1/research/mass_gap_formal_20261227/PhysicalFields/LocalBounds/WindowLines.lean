import LocalBounds.ReferenceLines
import LocalBounds.TwoRadial
/-! One unit-band remainder, two independently restored unit-band
N measurements and one M expansion on a cofinal set of cuts.
The gradient and the collision descent are both constructed. -/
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

def Compose.windowRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A))
    (D₀ : AngularExpansion Ω E₀ E₁) (w₀ : Ω) (N : AngularWord P (E₁ × Z)) (Φ : AngularWord P Unit)
    (err : meanRemainder P d₀ X Y) (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (U W J : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (_ : AddCommGroup W) (_ : Module ℂ W)
    (A' : RotationTests U) (φ : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (shell : RotationShell R₀ A' φ J)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (G : AngularMotion D₀ N z (R₀.along (rayColumn z)) R₀.q)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    shellAxis A shell ∧
    (∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b) ∧
    (∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b) ∧
    (∀ i j, Y z i (Q j) =ᶠ[atTop] Φ.test () (L₀ i j)) ∧
    fieldStabilizer A G w₀ ∧
    bandRemainder s zero_lt_one (rawU q ℓ v w)
      (fun t => sampleForm F label (localExpansion (meanWords err z) G.U (rayColumn z) (D₀.ev w₀) t)) ∧
    integerRestored s (rawM q ℓ v w) m₀ B₀.field

def Compose.windowLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (S : DottedSpin V Z) (P : Separated I V)
    (w₀ : Ω) (v₀ : V) (N : AngularWord P (E₁ × Z)) (fp : FinitePart)
    (Φ : AngularWord P Unit) (n : ℕ) (d₀ : Fin n → ℝ → ℂ) (X : Fin n → firstForm V)
    (Y : Z → Fin 2 → I → ℝ → ℂ) (err : meanRemainder P d₀ X Y),
    referenceComponents M A S v₀ ∧ (∀ j, firstTensor A (X j)) ∧
    (∀ j, fp.value (Φ.test () j) - v^2 * P.eval j one = P.eval j (S.q v₀)) ∧
    S.target (S.q v₀) = S.q v₀ ∧
    angularBasis N ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, windowRay M A label a one v rot D₀ w₀ N Φ err hz.1 w

theorem Compose.reference_windows {rot : pointRotations M (restrictSpin A)}
    (lines : referenceLines M A label a one v rot) : windowLines M A label a one v rot := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,K,fp,n₀,Φ,n,d₀,X,Y,err,ref,law,scalar,target,
    basis,all⟩ := lines w hw hu
  refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,S,P,K.w,K.v,K.N,fp,Φ,n,d₀,X,Y,err,ref,law,scalar,target,
    gradient_basis K,?_,?_⟩
  · intro u h
    exact ⟨n₀,K.ray u,fun t ht _ _ => basis u h t ht _ _⟩
  intro z hz
  obtain ⟨U,W,J,_,_,_,_,A',φ,shell,Q,L₀,G,B₀,m₀,cartan,mq,mp,first,stable,shared,radial⟩ :=
    all z hz
  exact ⟨U,W,J,inferInstance,inferInstance,inferInstance,inferInstance,A',φ,shell,Q,L₀,G,
    B₀,m₀,cartan,mq,mp,first,stable,core_remainder zero_lt_one shared,
    fun _ t ht _ _ => radial t ht _ _⟩

theorem Compose.window_laboratory (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (c : chargeColumns M A) (poly : tensorOrbits A)
    (stationary : ∀ i j, M.deriv i j one = 0)
    {rot : pointRotations M (restrictSpin A)} (lines : windowLines M A label a one v rot) :
    laboratoryLines M A label a one v (readFromTests (samples_physical loc h)) := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,w₀,v₀,N,fp,Φ,n,d₀,X,Y,err,ref,law,scalar,target,
    lin,basis,all⟩ := lines w hw hu
  let read := readFromTests (samples_physical loc h)
  obtain ⟨B₁,B₂,hb⟩ := two_radial loc hw hu D₀ S w₀ v₀ (read 1) lin (restrictSpin A) basis
  let K := gradientFromPair D₀ S w₀ v₀ (read 1) lin B₁ B₂
  refine ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,S,P,K,fp,0,reference_dotted ref,hb,?_⟩
  intro z hz rel
  obtain ⟨U,W,J,_,_,_,_,A',φ,shell,Q,L₀,G,B₀,m₀,cartan,mq,mp,first,stable,shared,radial⟩ :=
    all z hz
  let C := referenceDescent K fp c poly rot hz.1 ref err law scalar target stationary shell
    cartan Q L₀ mq mp first
  refine ⟨(fun e => read e (C.primitive + G.primitive fp w₀) +
      restoreBand s m₀ e (B₀.integrated fp)),(fun e => read e ((referenceFrame c ref hz.1).higher v₀)),
    U,W,J,inferInstance,inferInstance,inferInstance,inferInstance,
    rotatedFields rot (axis_companion hz.1),fieldBoost c poly hz.1,A',φ,shell,
    referenceFrame c ref hz.1,C,G,B₀,m₀,rfl,rfl,rotated_slots rot _,boost_axes c poly hz.1,
    ⟨(spinTurn z (axis_companion hz.1)).val,fun _ => rfl⟩,stable,?_,?_,rfl,rfl⟩
  · intro e he
    exact (angular_cut_iff loc h hw hu (test_components rel v) _ he.1).mp
      (subband_remainder shared he.1 he.2)
  · intro e he
    exact (radial_cut_iff loc hw hu (test_components rel v) B₀ he).mp
      (cofinal_restored.mp radial e he)

#print axioms XuGap.Compose.reference_windows
#print axioms XuGap.Compose.window_laboratory
end XuGap

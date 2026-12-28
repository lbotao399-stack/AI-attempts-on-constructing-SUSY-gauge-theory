import LocalBounds.CircularLines
import LocalBounds.FittedMotion
import LocalBounds.MeanComparison
import LocalBounds.ScalarComparison
import LocalBounds.JointFit
/-! Scalar readings in the same separated family determine the local
words. The comparison on the physical unit band may use a different
finite-dimensional approximation from every angular mode. -/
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

attribute [local instance] mean_finite

def Compose.observedRay (M : PointMultiplet q.physical V τ) (A : SL2 →* (V ≃ₗ[ℂ] V))
    (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A)
    (D₀ : AngularExpansion Ω E₀ E₁) (w₀ : Ω) (P : Separated I V)
    (T₀ T₁ : modeTests I E₁) (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ)
    (hz : direction z 0 = 1) (w : Momentum) : Prop :=
  let ℓ := frameLabels M label a one (restrictSpin A) v z w
  let R₀ := rotatedFields rot (axis_companion hz)
  ∃ (readings : shellReadings euAnnulus V I) (κ : ℂ)
    (Q : I → I) (L₀ : Fin 2 → I → I)
    (J : I → I) (U₀ : modeTests I E₀) (H₀ : modeTests I E₁)
    (B₀ : WilsonWord (Op H)) (m₀ : ℕ),
    euParts R₀ readings ∧ pairWard R₀ (A spinCenter).toLinearMap Q readings ∧
    shellSeries P readings ∧ κ ≠ 0 ∧ stressRotation R₀ euUnitTests A P readings κ ∧
    (∀ j b, P.eval j (D1.barz M (perp z) b) = P.eval (Q j) b) ∧
    (∀ i j b, P.eval j (D1.pz M z i b) = P.eval (L₀ i j) b) ∧
    (∀ i j, meanSample Y₀ z i (Q j) =ᶠ[atTop] Z₀ (L₀ i j)) ∧
    basisFit P U₀ ∧ basisFit P H₀ ∧
    (∀ j x, P.eval j (R₀.along (rayColumn z) x) = P.eval (J j) x) ∧
    (∀ b j, ∀ᶠ t in atTop, U₀ j t (D₀.d b) = spinAt T₀ T₁ (b,z) (J j) t + H₀ (Q j) t b) ∧
    compactReadings poly hz D₀.d (D₀.ev w₀) P H₀ ∧
    measuredBand F label P zero_lt_one (rawU q ℓ v w)
      (combinedMeasurement (meanSample Y₀ z) (modeAt U₀ (D₀.ev w₀)) (rayColumn z)) ∧
    integerRestored s (rawM q ℓ v w) m₀ B₀.field

def Compose.observedLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (Ω E₀ E₁ I : Type) (_ : MeasurableSpace Ω)
    (_ : NormedAddCommGroup E₀) (_ : InnerProductSpace ℂ E₀) (_ : FiniteDimensional ℂ E₀)
    (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℂ E₁) (_ : FiniteDimensional ℂ E₁)
    (D₀ : AngularExpansion Ω E₀ E₁) (P : Separated I V)
    (w₀ : Ω) (fp : FinitePart) (T₀ T₁ : modeTests I E₁)
    (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ),
    basisFit P T₀ ∧ basisFit P T₁ ∧ localFit P Z₀ ∧
    measuredInvariant P Z₀ one v A ∧
    (∃ ψ, ∀ j, fp.value (Z₀ j) - v^2 * P.eval j one = P.eval j (M.bar 1 ψ)) ∧
    basisFit P (meanInput Y₀) ∧ measuredFirst P Y₀ A ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, observedRay M A label a one v rot poly D₀ w₀ P T₀ T₁ Z₀ Y₀ hz.1 w

theorem Compose.observed_ray (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)} {w₀ : Ω} {N : AngularWord P (E₁ × Z)}
    {T₀ T₁ : modeTests I E₁} {Z₀ : I → ℝ → ℂ} {Y₀ : I → ℝ → firstForm ℂ}
    {err : meanRemainder P d₀ X (meanSample Y₀)} {hz : direction z 0 = 1}
    (eN : N.test = spinAt T₀ T₁) (eΦ : Φ.test () = Z₀)
    (ray : observedRay M A label a one v rot poly D₀ w₀ P T₀ T₁ Z₀ Y₀ hz w) :
    circularRay M A label a one v rot poly D₀ w₀ N Φ err hz w := by
  obtain ⟨readings,κ,Q,L₀,J,U₀,H₀,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    first,uf,hf,hp,move,cov,band,radial⟩ := ray
  let R₀ := rotatedFields rot (axis_companion hz)
  obtain ⟨G,eU,_,compact⟩ := fitted_motion (p:=R₀.along (rayColumn z)) (q:=R₀.q)
    (D:=D₀) (w:=w₀) (Q:=Q) (L:=J) eN uf hf hp mq move cov
  obtain ⟨im,fit⟩ := combined_fit (meanWords err z) G.U (rayColumn z) (D₀.ev w₀)
  rw [eU] at fit
  refine ⟨readings,κ,Q,L₀,G,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    ?_,compact,band_from_fit loc h band im fit,radial⟩
  rw [eΦ]
  exact first

theorem Compose.observed_circular (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)}
    (raw : observedLines M A label a one v rot poly) :
    circularLines M A label a one v rot poly := by
  intro w hw hu
  obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,P,w₀,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,
    tested,mean,trans,basis,all⟩ := raw w hw hu
  obtain ⟨N,eN,lin⟩ := fitted_spin fit fit'
  obtain ⟨Φ,eΦ,fixed,pre⟩ := measured_chiral scalar inv tested
  obtain ⟨n,d₀,X,err,law⟩ := measured_mean mean trans
  exact ⟨Ω,E₀,E₁,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D₀,P,w₀,N,fp,Φ,n,d₀,X,meanSample Y₀,err,fixed,pre,law,lin,basis,
    fun z hz => observed_ray loc h (err:=err) eN eΦ (all z hz)⟩

#print axioms XuGap.Compose.observed_ray
#print axioms XuGap.Compose.observed_circular
end XuGap

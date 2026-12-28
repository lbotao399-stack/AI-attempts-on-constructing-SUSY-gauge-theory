import LocalBounds.MarkedRead
import LocalBounds.MarkedMotion
import LocalBounds.EuclideanLines
/-! Only one pair of lifted columns per spatial direction, and
one lifted angular reading per frame. All separated comparisons
in the angular reduction take place at compact parameters. -/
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

attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul
attribute [local instance] mean_finite

def Compose.markedLines (M : PointMultiplet q.physical V τ)
    (A : SL2 →* (V ≃ₗ[ℂ] V)) (label : Bool → V → Λ) (a one : V) (v : ℂ)
    (rot : pointRotations M (restrictSpin A)) (poly : tensorOrbits A) : Prop :=
  ∀ w : Momentum, w 0 = 0 → ‖w‖ = 1 →
  ∃ (I : Type) (P : Separated I V) (fp : FinitePart) (T₀ T₁ : I → ℝ → ℂ)
    (Z₀ : I → ℝ → ℂ) (Y₀ : I → ℝ → firstForm ℂ),
    localFit P T₀ ∧ localFit P T₁ ∧ localFit P Z₀ ∧
    scalarCompact P Z₀ one v poly ∧
    (∃ ψ, ∀ j, fp.value (Z₀ j) - v^2 * P.eval j one = P.eval j (M.bar 1 ψ)) ∧
    basisFit P (meanInput Y₀) ∧ firstCompact P Y₀ poly ∧
    (∀ u ∈ ({UniformGradient.north, UniformGradient.south} : Set Z),
      unitRadial s (rawN q (frameLabels M label a one (restrictSpin A) v u w) v w)) ∧
    ∀ z : Z, ∀ hz : orthogonalFrame z w, markedRay M A label a one v rot poly P T₀ T₁ Z₀ Y₀ hz.1 w

theorem Compose.marked_euclidean_ray (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)} {N : AngularWord P (ℂ × Z)}
    {T₀ T₁ Z₀ : I → ℝ → ℂ} {Y₀ : I → ℝ → firstForm ℂ}
    {err : meanRemainder P d₀ X (meanSample Y₀)} {hz : direction z 0 = 1}
    (eN : N.test = spinAt (markedMode T₀) (markedMode T₁)) (eΦ : Φ.test () = Z₀)
    (f₀ : localFit P T₀) (f₁ : localFit P T₁)
    (ray : markedRay M A label a one v rot poly P T₀ T₁ Z₀ Y₀ hz w) :
    euclideanRay M A label a one v rot markedAngular 1 N Φ err hz w := by
  obtain ⟨readings,κ,Q,L₀,J,H₀,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    first,hf,hp,cov,band,radial⟩ := ray
  let R₀ := rotatedFields rot (axis_companion hz)
  obtain ⟨G,eU,stable⟩ := marked_motion (p:=R₀.along (rayColumn z)) (q:=R₀.q)
    (Q:=Q) (J:=J) eN f₀ f₁ hf hp mq cov
  obtain ⟨im,fit⟩ := combined_fit (meanWords err z) G.U (rayColumn z) (markedAngular.ev 1)
  rw [eU] at fit
  refine ⟨readings,κ,Q,L₀,G,B₀,m₀,parts,ward,series,nz,stress,mq,mp,
    ?_,stable,band_from_fit loc h band im fit,radial⟩
  rw [eΦ]
  exact first

theorem Compose.marked_euclidean (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) {poly : tensorOrbits A}
    {rot : pointRotations M (restrictSpin A)}
    (raw : markedLines M A label a one v rot poly) :
    euclideanLines M A label a one v rot := by
  intro w hw hu
  obtain ⟨I,P,fp,T₀,T₁,Z₀,Y₀,fit,fit',scalar,inv,tested,mean,trans,basis,all⟩ := raw w hw hu
  obtain ⟨N,eN,lin⟩ := fitted_spin (marked_fit fit) (marked_fit fit')
  obtain ⟨Φ,eΦ,fixed,pre⟩ := compact_measured_chiral scalar inv tested
  obtain ⟨n,d₀,X,err,law⟩ := compact_measured_mean mean trans
  exact ⟨SU2,ℂ,ℂ,I,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,markedAngular,P,1,N,fp,Φ,n,d₀,X,meanSample Y₀,err,
    fixed,pre,law,lin,basis,fun z hz =>
      marked_euclidean_ray loc h (err:=err) eN eΦ fit fit' (all z hz)⟩

#print axioms XuGap.Compose.marked_euclidean_ray
#print axioms XuGap.Compose.marked_euclidean
end XuGap

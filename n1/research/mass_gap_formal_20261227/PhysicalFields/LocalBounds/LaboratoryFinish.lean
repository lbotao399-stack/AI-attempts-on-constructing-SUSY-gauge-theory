import LocalBounds.LaboratoryLines
import LocalBounds.FramePower
import LocalBounds.CompactRequests
/-! Both finite covers now receive the physical point labels.
N is allowed to be the compact-test quotient of M. All products,
limits and gradients refer to M on the original Hilbert space. -/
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
variable {n : Spatial} {j : ℝ} {p : Bool}


attribute [local instance] rotation_compact rotationSpace rotationBorel rotationMeasMul

theorem Compose.laboratory_finish (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (cov : slotCovariant T M encode A) (stat : slotStatistics M encode A)
    (turn : ∀ k : SU2, turnsFamily F (T k.val)) (var : rawVariations F q) (law : dottedLaw q T)
    (hv : v ≠ 0)
    (lines : laboratoryLines M A label a one v (readFromTests (samples_physical loc h)))
    {V' τ' : Type} [AddCommGroup V'] [Module ℂ V']
    {N : PointMultiplet q.physical V' τ'} {enc : Hook.S → τ'}
    {R' : SU2 →* (V' ≃ₗ[ℂ] V')} (rot : pointRotations N R')
    (frames : ∀ z w, orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      compactFields (F:=F) N R' enc v (frameLabels M label a one (restrictSpin A) v z w) hz w)
    (power : ∀ {L : Finset UniformGradient.Chart} (p : Probe L),
      let l := frameLabels M label a one (restrictSpin A) v p.spinor p.w
      siteWeights T F p l ∧ sitePowers F l)
    {result : Prop} (request : from_compact (F:=F) N enc (physicalProj m Spectral.timelike) result) :
    result := by
  obtain ⟨Γ,X,Y,k⟩ := choose_laboratory lines
  obtain ⟨L,_,t,N₀,_,r,finish⟩ := request
  let frame {C : Finset UniformGradient.Chart} (p : Probe C) :=
    frames p.spinor p.w (frame_valid p) (companion p)
  have probe {C : Finset UniformGradient.Chart} (p : Probe C) :
      let x := compactSite rot (frame p)
      startIdentity v p x Γ (X p.spinor p.w) (Y p.spinor p.w) ∧
      transferBounds hv p x (X p.spinor p.w) (Y p.spinor p.w) ∧
      timelikeSites (physicalProj m Spectral.timelike) hv p x x (X p.spinor p.w) (Y p.spinor p.w) := by
    obtain ⟨Ω,E₀,E₁,I,_,_,_,_,_,_,_,D₀,S,P,K,fp,n₀,parts,basis,grad,expan⟩ :=
      k p.spinor p.w (frame_valid p) (compact_descent rot (frame p))
    obtain ⟨wt,pw⟩ := power p
    have hx := compact_components rot (frame p)
    obtain ⟨hb,hs,ha,he⟩ := frame_parities h a one (restrictSpin A) v p.spinor p.w
    exact ⟨laboratory_start loc h stat p hx grad basis expan,
      laboratory_bounds reg loc h T unit mul strong motion cov stat turn var law hv p
        hx hb hs ha he wt pw parts expan⟩
  exact finish R' rot v hv (frameLabels M label a one (restrictSpin A) v) Γ X Y
    (fun p _ => ⟨frame p,(probe p).1,(probe p).2.1⟩) (fun p _ => ⟨frame p,probe p⟩)

#print axioms XuGap.Compose.laboratory_finish
end XuGap

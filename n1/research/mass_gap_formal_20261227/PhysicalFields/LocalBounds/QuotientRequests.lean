import LocalBounds.QuotientFrame
import LocalBounds.MeasuredRequests
import LocalBounds.SlotParity
/-! Eliminate both independent charge transformations without any
faithfulness condition on the abstract test encoding. The measured
labels in the request are chosen in the original multiplet. -/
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

theorem Compose.measured_mono {l : Z → Momentum → Fin 4 → Λ} {ξ : ℂ}
    {P Q : Prop} (request : measuredRequests (F:=F) (q:=q) T l v ξ P) (imp : P → Q) :
    measuredRequests (F:=F) (q:=q) T l v ξ Q := by
  obtain ⟨t,h,finish⟩ := request
  refine ⟨t,h,?_⟩
  intro Ω A D₁ I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₀ P S K fp cut X Y₁ expand
  exact imp (finish Ω A D₁ I Y E T W J O D₀ P S K fp cut X Y₁ expand)

theorem Compose.quotient_requests (loc : F.Local g q.positive hookTests)
    (h : sampleLabels M encode label) (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (cov : slotCovariant T M encode A) (law : dottedLaw q T)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (scalar : ∀ r, A r M.X = M.X)
    (vector : ∀ r i j, A r (M.J i j) =
      D1.mix (matrixColumn r i) (D1.jz M (bar (matrixColumn r j))))
    (v ξ : ℂ) (hξ : ξ ≠ 0) (root : v^2 = ξ)
    (hv : (F.point (label false a)).form s.Ω s.Ω = v)
    (base : B (fourDotted (1,0)) = M.Bstar)
    (quartic : ∀ r z, A r (B (fourDotted z)) = B (fourDotted (dottedImage r z)))
    {result : Prop}
    (request : from_smear_covariance (F:=F) T (compactMultiplet M encode) compactProbe result) :
    measuredRequests (F:=F) (q:=q) T (frameLabels M label a one (restrictSpin A) v) v ξ result := by
  have stable : ∀ r : SL2, ∀ {b}, b ∈ compactKernel M encode →
      A r b ∈ compactKernel M encode := slot_invariant h cov unit mul strong motion
  have vc := quotient_covariant stable cov
  have rot := quotient_rotations h cov law unit mul strong motion vector stable
  have h' := quotient_samples h
  have base' : ((compactKernel M encode).mkQ.comp B) (fourDotted (1,0)) =
      (compactMultiplet M encode).Bstar := congrArg (compactKernel M encode).mkQ base
  have quartic' := quotient_quartic stable quartic
  have prim := slot_primitive h' vc unit mul strong motion base' quartic'
  refine measured_frames T h' rot v ξ hξ root (quotient_vacuum (sample_vacuum loc h ha hv))
    (frameLabels M label a one (restrictSpin A) v) ?_ (frame_parities h a one (restrictSpin A) v)
    ?_ ?_ prim request
  · intro z w _ hz
    exact quotient_frame stable (frame_samples h ha ho (restrictSpin A) v hz w)
  · exact slot_component (X:=fun _ : Unit => (compactMultiplet M encode).X) (ρ:=fun _ i => i)
      vc (fun r _ => quotient_fixed stable scalar (spinTranspose r))
  · exact slot_component (X:=fun z => ((compactKernel M encode).mkQ.comp B) (fourDotted z))
      (ρ:=pullSpinor) vc (fun r z => quartic' (spinTranspose r) z)

#print axioms XuGap.Compose.measured_mono
#print axioms XuGap.Compose.quotient_requests
end XuGap

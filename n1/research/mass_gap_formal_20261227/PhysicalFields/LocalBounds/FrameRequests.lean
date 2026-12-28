import LocalBounds.FrameLabels
/-! Merge the finite requests into pairs of directions. All tensor
expansions below use the one assigned family of parity labels. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap ContDiff ENat
namespace XuGap
open Compose UniformGradient
open Continuum
open Displace.Terms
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

def Compose.orthogonalFrame (z : Z) (w : Momentum) : Prop :=
  direction z 0 = 1 ∧ ray z w = 0 ∧ w 0 = 0 ∧ ‖w‖ = 1

theorem Compose.frame_valid (p : Probe L) : orthogonalFrame p.spinor p.w :=
  ⟨p.normalized.1,p.normalized.2.1,p.spatial,p.unit⟩

def Compose.frameRequests (spin : SL2 → H ≃ₗᵢ[ℂ] H) (h : sampleLabels M encode label)
    (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (rot : pointRotations M R) (v ξ : ℂ)
    (result : Prop) : Prop :=
  ∃ sites : Finset (Z × Momentum), (∀ y ∈ sites, orthogonalFrame y.1 y.2) ∧
    ∀ (Ω A B I Y E T W J O : Type) [MeasurableSpace Ω]
      [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
      [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
      [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
      (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
      (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
      (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E),
      (∀ y ∈ sites, ∀ hz : det y.1 (perp y.1) = 1,
        tensorExpansion spin T W J O K fp cut ξ y.1 y.2
          (compactSite rot (frame_samples h ha ho R v hz y.2)) (X y.1 y.2) (Y₁ y.1 y.2)) →
      result

theorem Compose.samples_reduce (loc : F.Local g q.positive hookTests)
    (spin : SL2 → H ≃ₗᵢ[ℂ] H) (h : sampleLabels M encode label)
    (ha : scalarSample M encode a) (ho : unitSample M encode one)
    (rot : pointRotations M R) (v ξ : ℂ) (hξ : ξ ≠ 0) (root : v^2 = ξ)
    (hv : (F.point (label false a)).form s.Ω s.Ω = v)
    (hX : smearCovariant spin M encode (fun _ : Unit => M.X) (fun _ i => i))
    (hB : smearCovariant spin M encode (fun z => B (fourDotted z)) pullSpinor)
    (tensor : primitiveTensor M R encode B)
    {result : Prop} (request : from_smear_covariance spin M encode result) :
    frameRequests spin h ha ho rot v ξ result := by
  classical
  obtain ⟨L,_,t,N,_,r,C,_,b,_,Sⱼ,Sᵦ,finish⟩ := request
  let f {Q : Finset UniformGradient.Chart} (p : Probe Q) := (p.spinor,p.w)
  refine ⟨t.image f ∪ r.image f,?_,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with ht | hr
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact frame_valid p
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
      exact frame_valid p
  intro Ω A D₁ I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₀ P S K fp cut X Y₁ expand
  refine finish R rot v ξ hξ root (frameLabels M label a one R v)
    Ω A D₁ I Y E T W J O D₀ P S K fp cut X Y₁ B hX hB tensor
    (fun c _ => sample_current h c) (fun c _ => sample_quartic h tensor c)
    (sample_vacuum loc h ha hv) (fun p _ => sample_odd h p) ?_ ?_
  · intro p hp
    exact ⟨frame_samples h ha ho R v (companion p) p.w,
      expand (f p) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hp)) (companion p),
      frame_parities h a one R v p.spinor p.w⟩
  · intro p hp
    exact ⟨frame_samples h ha ho R v (companion p) p.w,
      expand (f p) (Finset.mem_union_right _ (Finset.mem_image_of_mem f hp)) (companion p),
      frame_parities h a one R v p.spinor p.w⟩

#print axioms XuGap.Compose.frame_valid
#print axioms XuGap.Compose.samples_reduce
end XuGap

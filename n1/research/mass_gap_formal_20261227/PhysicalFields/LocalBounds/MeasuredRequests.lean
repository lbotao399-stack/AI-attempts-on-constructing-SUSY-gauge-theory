import LocalBounds.FrameRequests
/-! Reduce to a finite collection of the original measured labels.
For every requested site the test relations are proved, so the
subsequent expansion implication has an inhabited proof domain. -/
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

def Compose.measuredRequests (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (l : Z → Momentum → Fin 4 → Λ) (v ξ : ℂ) (result : Prop) : Prop :=
  ∃ sites : Finset (Z × Momentum), (∀ y ∈ sites, orthogonalFrame y.1 y.2 ∧
      testRelations hookTests F q (l y.1 y.2) y.1 y.2) ∧
    ∀ (Ω A B I Y E T W J O : Type) [MeasurableSpace Ω]
      [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
      [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
      [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T] [Module ℂ T]
      [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
      [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
      (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
      (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
      (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E),
      (∀ y ∈ sites, ∀ rel : testRelations hookTests F q (l y.1 y.2) y.1 y.2,
        tensorExpansion spin T W J O K fp cut ξ y.1 y.2
          (testSite rel v) (X y.1 y.2) (Y₁ y.1 y.2)) →
      result

theorem Compose.measured_frames (spin : SL2 → H ≃ₗᵢ[ℂ] H)
    (h : sampleLabels M encode label) (rot : pointRotations M R)
    (v ξ : ℂ) (hξ : ξ ≠ 0) (root : v^2 = ξ) (hv : scalarVacuum M encode v)
    (l : Z → Momentum → Fin 4 → Λ)
    (frames : ∀ z w, orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      compactFields M R encode v (l z w) hz w)
    (par : ∀ z w, F.parity (l z w 3) = false ∧ F.parity (l z w 0) = false ∧
      F.parity (l z w 1) = true ∧ F.parity (l z w 2) = true)
    (hX : smearCovariant spin M encode (fun _ : Unit => M.X) (fun _ i => i))
    (hB : smearCovariant spin M encode (fun z => B (fourDotted z)) pullSpinor)
    (tensor : primitiveTensor M R encode B)
    {result : Prop} (request : from_smear_covariance spin M encode result) :
    measuredRequests (F:=F) (q:=q) spin l v ξ result := by
  classical
  obtain ⟨L,_,t,N,_,r,C,_,b,_,Sⱼ,Sᵦ,finish⟩ := request
  let f {Q : Finset UniformGradient.Chart} (p : Probe Q) := (p.spinor,p.w)
  have frame {Q : Finset UniformGradient.Chart} (p : Probe Q) :=
    frames p.spinor p.w (frame_valid p) (companion p)
  refine ⟨t.image f ∪ r.image f,?_,?_⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with ht | hr
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨frame_valid p,compact_descent rot (frame p)⟩
    · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hr
      exact ⟨frame_valid p,compact_descent rot (frame p)⟩
  intro Ω A D₁ I Y E T W J O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D₀ P S K fp cut X Y₁ expand
  refine finish R rot v ξ hξ root l
    Ω A D₁ I Y E T W J O D₀ P S K fp cut X Y₁ B hX hB tensor
    (fun c _ => sample_current h c) (fun c _ => sample_quartic h tensor c)
    hv (fun p _ => ⟨fun t => (frame p t).2.1,(par _ _).2.2.1⟩) ?_ ?_
  · intro p hp
    exact ⟨frame p,expand (f p) (Finset.mem_union_left _ (Finset.mem_image_of_mem f hp))
      (compact_descent rot (frame p)),par _ _⟩
  · intro p hp
    exact ⟨frame p,expand (f p) (Finset.mem_union_right _ (Finset.mem_image_of_mem f hp))
      (compact_descent rot (frame p)),par _ _⟩

#print axioms XuGap.Compose.measured_frames
end XuGap

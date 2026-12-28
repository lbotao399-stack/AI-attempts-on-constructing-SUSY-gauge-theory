import LocalBounds.SmearRequests
import LocalBounds.FrameRequests
import LocalBounds.SitePowers
/-! Recover the four single-field estimates without making any
choice of collision data. All auxiliary probes use the same labels.
Consequently no auxiliary product expansion is requested. -/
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

theorem Compose.frame_power (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (cyclic : (F.build g q.positive hookTests loc).HilbertCyclic)
    (sample : sampleLabels M encode label)
    (a : Packet) (G : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (G t ht).trans = m.tr t ∧ (G t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (G t ht).test n = encode (a.probe hookTests n))
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (var : rawVariations F q) (law : dottedLaw q T)
    (vector : formCovariant s T read (vectorCurrent M) (fun h w => spinTest h w))
    (hX : smearCovariant T M encode (fun _ : Unit => M.X) (fun _ i => i))
    (hB : smearCovariant T M encode (fun z => B (fourDotted z)) pullSpinor)
    (tensor : primitiveTensor M R encode B) (vacuum : scalarVacuum M encode v)
    (l : Z → Momentum → Fin 4 → Λ)
    (frames : ∀ z w, orthogonalFrame z w → ∀ hz : det z (perp z) = 1,
      compactFields M R encode v (l z w) hz w)
    (par : ∀ z w, F.parity (l z w 3) = false ∧ F.parity (l z w 0) = false ∧
      F.parity (l z w 1) = true ∧ F.parity (l z w 2) = true)
    (p : Probe L) :
    siteWeights T F p (l p.spinor p.w) ∧ sitePowers F (l p.spinor p.w) := by
  classical
  obtain ⟨W,_,sp⟩ := BoostCover.axes_span 4 0 isOpen_univ univ_nonempty
  have quartic := quartic_covariance loc a G same test sp (fun c _ => sample_quartic sample tensor c) hB
  have frame (r : Probe L) := frames r.spinor r.w (frame_valid r) (companion r)
  have scalar := scalar_covariance loc a G same test mul motion hX (fun f => (frame p f).1)
  have wt := derived_weights reg loc a G same test T unit mul strong motion
    law scalar vector quartic tensor p (frame p)
  obtain ⟨S,U,orders⟩ := physical_orders loc cyclic a G same test T unit mul strong motion var law
  obtain ⟨hj,hu⟩ := orders
    (fun c _ => even_sample reg loc a G same test T unit mul strong motion
      (chart_current_degree vector c) (sample_current sample c)) B
    (fun c _ => even_sample reg loc a G same test T unit mul strong motion
      (quartic_sample_degree quartic c) (sample_quartic sample tensor c))
  let b := Finset.univ.image (sixAt p)
  have basis : ∃ r : Probe L, ∀ i, sixAt r i ∈ b :=
    ⟨p,fun i => Finset.mem_image_of_mem (sixAt p) (Finset.mem_univ i)⟩
  have aux : ∀ r ∈ b, nullSample T M encode r (l r.spinor r.w 1) := by
    intro r _
    exact degree_null reg loc a G same test T unit mul strong motion law vector r
      ⟨fun f => (frame r f).2.1,(par _ _).2.2.1⟩
  obtain ⟨_,hs,ha,_⟩ := par p.spinor p.w
  have ps := scalar_power loc cyclic a T unit mul strong motion vacuum
    (fun f => (frame p f).1) hs aux basis
  have pb := primitive_power loc a G same test T unit mul strong motion
    tensor hj hu p (frame p) ha wt
  exact ⟨wt,odd_orders loc a G same test T unit mul strong motion aux basis p (frame p) ps pb ha wt⟩

#print axioms XuGap.Compose.frame_power
end XuGap

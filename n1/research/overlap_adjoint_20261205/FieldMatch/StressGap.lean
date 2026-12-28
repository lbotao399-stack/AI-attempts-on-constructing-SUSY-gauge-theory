import StressProbes

/-!
# One positive threshold from the conserved physical stress

The expansion, field powers, nonzero root and continuum structure
are inputs. The zero trace correction is used inside the projected observable only.
The tensor expansion includes the Wilson decay and site product identifications.
No separate six-product bound, timelike suppression or spectral threshold is used.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}

theorem gap_of_conserved_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {stressField : D1.Vec → D1.Vec → V}
    (symm : ∀ u v, stressField u v = stressField v u)
    (id : D1.Stress M stressField κ)
    (raw : PhysicalHook.Primaries M C encode stressField)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T)
    (cyclic : (Ψ.build g q.positive hookTests loc).HilbertCyclic)
    (variations : rawVariations Ψ q)
    (T : SL2 → H ≃ₗᵢ[ℂ] H)
    (unit : ∀ v, T 1 v = v) (mul : ∀ h k v, T (h*k) v = T h (T k v))
    (strong : ∀ v, Continuous (fun h => T h v))
    (motion : ∀ h x v, m.U x (T h v) = T h (m.U (spinTest h x) v))
    (turn : ∀ k : SU2, turnsFamily Ψ (T k.val)) (law : dottedLaw q T)
    (field : ∀ h f, HasCompactSupport (Hook.S.val f) → ∀ i,
      T h (axialTest C f (spinTest h (Hook.e i))) =
        axialTest C (spinTestFunction h f) (Hook.e i))
    (R : SU2 →* (V ≃ₗ[ℂ] V)) (rot : pointRotations M R) (v ξ : ℂ)
    (hξ : ξ ≠ 0) (root : v^2 = ξ) (labels : Z → Momentum → Fin 4 → Λ)
    (Ω A B I Y E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ h : compactFields M R encode v (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion T T₀ W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        Ψ.parity (l 0) = false ∧ Ψ.parity (l 1) = true ∧
        Ψ.parity (l 2) = true ∧ Ψ.parity (l 3) = false ∧
        siteWeights T Ψ p l ∧ sitePowers Ψ l) :
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      ∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  obtain ⟨L,hL,tests,N,hN,strict,finish⟩ :=
    probes_with_stress g Ψ q loc C M o hk a encode read F same test symm id raw stress cons cyclic
      variations T unit mul strong motion turn law field
  obtain ⟨d,hd,vals,hp,hr,spec⟩ := finish R rot v ξ hξ root labels Ω A B I Y E T₀ W J O
    D₀ P S K fp cut X Y₁ (fun p _ => data L hL p) (fun p _ => data N hN p)
  refine ⟨d,hd,?_,vals,hp,rank_one hd.le hr,?_⟩
  · have h := s.action s.Ω
    rw [s.ground] at h
    exact h
  · have future := (physical_spectrum q T unit mul strong motion).2.2.2.2.1
    intro z hz
    exact (spec z hz).imp_right (fun h => ⟨(norm_nonneg _).trans (future z hz),h⟩)

#print axioms XuGap.EnergyUnits.gap_of_conserved_fields
end EnergyUnits
end XuGap

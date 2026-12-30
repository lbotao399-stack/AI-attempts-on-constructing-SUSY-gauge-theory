import Recovered.Neutral
import MeshGap

/-! MeshGap with receipts on the same chosen stages and residual identities in place of box comparison. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
open XuGap.EnergyUnits
open Compose UniformGradient
open XuGap.Continuum (PointFamily Fields Sector Generators Charges Currents Ops hookTests)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000


attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
attribute [local instance] spinAct spin_measurable_action joint_columns_finite

variable {H : Type} {V τ : Type} {Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V]
    {U : Submodule ℂ H} {s : Sector U} {m : Continuum.Motion s} {g : Generators m}

variable {G₀ E₀ F₀ Y₀ I₀ J₀ α₀ : Type} [Group G₀] [MeasurableSpace G₀]
    [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
    [AddCommGroup Y₀] [Module ℂ Y₀] {l₀ : Filter α₀}
    {P₁ : Separated I₀ E₀} {P₂ : Separated J₀ F₀}
    {M₁ : MovingProbes P₁ l₀} {M₂ : MovingProbes P₂ l₀}
    {R₁ : NeutralRing G₀ E₀ F₀ Y₀} {m₁ : E₀ →ₗ[ℂ] ℂ}
    {S₁ : MagneticScales} {p₁ : MagneticGrid.PatchChoice}
    {W₁ R₂ J₁ r₁ D₁ a₁ e₁ ε₁ : ℝ} {d₁ : Caps} {x₁ : Sight p₁}
    {f₁ g₁ : C(UnitBox,ℝ)}
    {s₁ : Simultaneous x₁ f₁ g₁ ε₁ S₁ d₁ a₁ r₁ J₁ D₁ e₁ W₁}
    {v₁ v₂ : Terms s₁.scale}
    {A₁ : Boxes S₁} {l₁ : ℕ → ℕ} {z₁ : SectorLimits A₁ l₁}
    {R₃ : ℕ → ℝ} {P₃ : ∀ k, 0 < R₃ k}
    [l₀.NeBot] [MeasurableMul G₀] [NormedSpace ℝ E₀] [NormedSpace ℝ F₀]


theorem gap_of_recovered_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Continuum.Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    {χ : V} (raw : PhysicalHook.Primaries M C encode (D1.fzTensor M κ χ))
    (stress : C.StressLaw) (div : rawDivergence Ψ g C.stress)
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
    (R : SU2 →* (V ≃ₗ[ℂ] V)) (rot : pointRotations M R) (ξ : ℂ) (labels : Z → Momentum → Fin 4 → Λ)
    (Ω A B I Y E T₀ W J O : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup T₀] [Module ℂ T₀]
    [AddCommGroup W] [Module ℂ W] [NormedAddCommGroup O] [NormedSpace ℂ O]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [CompleteSpace E]
    (D₀ : AngularExpansion Ω A B) (P : Separated I Y) (S : DottedSpin Y Z)
    (K : Momentum → UnitGradient D₀ S P E) (fp : FinitePart)
    (cut : Momentum → ℝ → E →L[ℂ] Op H) (X Y₁ : Z → Momentum → E)
    (matchScalar : scalarReading M encode a D₀.μ P S fp ξ)
    (Z₁ : ShellSelection P₃ z₁) (io₁ : Receipts v₁ v₂ z₁)
    (mag : Residuals R₁ M₁ M₂ m₁ ξ z₁)
    (data : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ h : compactFields M R encode
        (scalar_vacuum M encode a) (labels p.spinor p.w) (companion p) p.w,
        let x := compactSite rot h
        tensorExpansion T T₀ W J O K fp cut ξ p.spinor p.w x (X p.spinor p.w) (Y₁ p.spinor p.w) ∧
        let l := labels p.spinor p.w
        Ψ.parity (l 0) = false ∧ Ψ.parity (l 1) = true ∧
        Ψ.parity (l 2) = true ∧ Ψ.parity (l 3) = false ∧
        siteWeights T Ψ p l) :
    let v := scalar_vacuum M encode a
    v^2 = ξ ∧ ξ ≠ 0 ∧ 2*v ≠ 0 ∧ v.im = 0 ∧
    (signal p₁ Z₁:ℂ) = v^2 * (MagneticGrid.profiles S₁ (3^p₁.j):ℂ) ∧
    0 < v₁.price / MagneticGrid.profiles S₁ (3^p₁.j) ∧
    v₁.price / MagneticGrid.profiles S₁ (3^p₁.j) ≤ v.re^2 ∧
    v.re^2 ≤ v₂.cap / MagneticGrid.profiles S₁ (3^p₁.j) ∧
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      ∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  intro v
  obtain ⟨L,hL,p,_⟩ := probe_for_spinor (x := (1,0)) (by simp)
  obtain ⟨h,_⟩ := data L hL p
  have root : v^2 = ξ :=
    vacuum_square T unit mul strong motion (fun f => (h f).1) D₀.prob matchScalar
  obtain ⟨hm,hp,hl,hu,hi⟩ := neutral_scalar s₁ Z₁ io₁ mag
  have hx := hp.trans_le hl
  have hξ : ξ ≠ 0 := fun hz => hx.ne' (by rw [hz,Complex.zero_re])
  obtain ⟨hv,hr,hn⟩ := simple_real_root root hx hi
  refine ⟨root,hξ,hn,hv,by rw [root,hm],hp,hl.trans_eq hr.symm,hr.trans_le hu,?_⟩
  apply gap_of_compact_fields g Ψ q loc C M o hk a encode read F same test raw stress div cyclic
    variations T unit mul strong motion turn law field R rot v ξ hξ root labels Ω A B I Y E T₀ W J O
    D₀ P S K fp cut X Y₁
  intro L hL p
  obtain ⟨h,exp,par,odd,aux,even,wt⟩ := data L hL p
  exact ⟨h,exp,par,odd,aux,even,wt,packet_center a (fun f => (h f).1)⟩

#print axioms XuGap.MagneticGrid.Recovered.gap_of_recovered_fields

end XuGap.MagneticGrid.Recovered
end

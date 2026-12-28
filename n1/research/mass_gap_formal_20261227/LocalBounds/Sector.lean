import LocalBounds.Common
import LocalBounds.Domain
import LocalBounds.Orientation
import LocalBounds.Probes

/-!
# Conditional extraction on one domain

The fields, gradients, probes, unbounded charges, common cut and full
vacuum sector all refer to the same `Continuum.Sector`. This file does
not construct the separated products or the joint spectral representation.
-/
noncomputable section
open Filter Topology MeasureTheory Asymptotics Set
open scoped InnerProductSpace
namespace XuGap
open Hook Compose
open Continuum (Fields Sector Motion Generators Charges Currents Ops hookTests Packet)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6000

local notation "Test" => SchwartzMap Momentum ℂ
local notation "adj" => ContinuousLinearMap.adjoint
local notation "lo" => 𝓝[>] (0 : ℝ)

variable {H V W Λ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {U : Submodule ℂ H} {s : Sector U} {m : Motion s} {g : Generators m}
    {φ : Fields m hookTests Λ} {q : Charges g φ.grade}
    {Z G B : Type*} [MeasurableSpace Z] [Group G] [MeasurableSpace G]
    [MulAction G Z] [MeasurableSMul₂ G Z] [MeasurableMul G]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {μ₀ : Measure Z} [SigmaFinite μ₀] {L : G → D2.V ≃L[ℝ] D2.V}
    {amp : Z → D2.V →L[ℝ] B} {freq : Z → D2.V →ₗ[ℝ] ℝ}
    {split : D2.Split H}

theorem Compose.charge_energy (q : Charges g φ.grade) : Energy q.cut s.HP := by
  intro d hd v
  exact (s.HP_apply hd.le v).trans (congrArg (fun N : Module.End ℂ U =>
    (N (s.cut.core hd.le v) : H)) q.time.symm)

theorem Compose.momentum_sectors (q : Charges g φ.grade)
    (comm : ∀ E, 0 < E → ∀ d i, Commute split.O (D2.charge q.physical q.cut d i E) ∧
      Commute split.N (D2.charge q.physical q.cut d i E)) :
    D2.Sector q.physical q.cut s.Ω split :=
  ⟨by rw [q.time]; exact s.ground,fun _ hd => s.fix hd.le,comm⟩

/-- The projected weak form on real compact tests fixes the blocks,
even for a different choice of the two approximate identities. -/
theorem Compose.real_components (g : Generators m) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) (κ : ℝ) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (physical : ∀ f : Hook.S, HasCompactSupport f.val → ∀ i,
      D1.tested M (encode f) (polarization M 0 o κ i) =
        (Hook.field C.T C.J (improvement o κ) (Currents.single i f)).act) :
    let D := D1.values M (D1.fzTensor M κ 0) read o κ
    (∀ i, Continuum.Represents m hookTests (C.Z (improvement o κ) i) (D i)) ∧
      ∃ (p : ℕ) (c : ℝ), 0 ≤ c ∧ ∀ i t, 0 < t → ‖D i t‖ ≤ c * (1+t)^p := by
  apply identified C g a 0 o κ read F same
  intro t ht n i
  rw [test t ht n]
  exact physical _ (a.valid hookTests n) i

/-- A generating smear already has its affiliation theorem. For a
complex linear combination one may use the closed graph assumption of
C.1 for the resulting even field in any slightly larger open region. -/
def Compose.local_smear (φ : Fields m hookTests Λ) (O : Set Spacetime) (A : Ops U) : Prop :=
  A ∈ φ.generators O ∨ (Commute φ.grade.core A.act ∧
    ∀ L, (∀ B ∈ φ.bounded O, Commute L B) → A.Reduces L L)

private theorem probe_on_smear (φ : Fields m hookTests Λ) (q : Charges g φ.grade)
    (cyclic : φ.EnergyCyclic) (locality : strong_local φ) (ward : super_local φ q)
    {r : ℝ} (hr : 0 < r) {A : Ops U} (ha : local_smear φ (diamond 0 r) A)
    (B : Op H) (hb : B ∈ (net φ q cyclic locality ward).probes 0 r) :
    ∃ L : Op H, A.Reduces L B := by
  rcases ha with ha|⟨he,hl⟩
  · have m := (net φ q cyclic locality ward).probe_graph (charge_units q).parity.symm hr
      (show A.act ∈ (net φ q cyclic locality ward).fields 0 r from ⟨_,ha,rfl⟩) B hb
    obtain ⟨L,hL⟩ := m
    exact ⟨L,fun z hz => (hL z hz).1,fun z hz => (hL z hz).2⟩
  refine ⟨B,?_⟩
  rcases hb with rfl|hb
  · change A.Reduces φ.grade.Γ φ.grade.Γ
    unfold Ops.Reduces
    rw [φ.grade.self,and_self]
    apply Ops.preserves_of_core
    intro x
    exact ⟨φ.grade.core x,rfl,congrArg (fun z : U => (z:H)) (DFunLike.congr_fun he.symm.eq x)⟩
  · apply hl
    exact Fields.commutant.mp fun C hc => hb _ ⟨C,hc,rfl⟩

theorem Compose.same_graph (φ : Fields m hookTests Λ) (q : Charges g φ.grade)
    (cyclic : φ.EnergyCyclic) (locality : strong_local φ) (ward : super_local φ q)
    {b : ℝ} (hb : 0 < b) (f : Test → Ops U)
    (member : ∀ r, 0 < r → ∀ a : Test, tsupport (⇑a) ⊆ Metric.ball 0 r →
      local_smear φ (diamond 0 (b*r)) (f a)) :
    (∀ a : Test, HasCompactSupport (⇑a) → ∀ x y : U,
       ⟪((f a).dagger.act x : H), (y : H)⟫_ℂ = ⟪(x : H), ((f a).act y : H)⟫_ℂ) ∧
      Affiliated ((net φ q cyclic locality ward).probes 0) b (fun a => (f a).act) := by
  constructor
  · intro a _ x y
    have p := (f a).dagger.pair x y
    rwa [Continuum.Ops.involution] at p
  · intro r hr a ha B hB
    obtain ⟨L,h,hstar⟩ := probe_on_smear φ q cyclic locality ward (mul_pos hb hr)
      (member r hr a ha) B hB
    exact ⟨L,fun z hz => ⟨h z hz,hstar z hz⟩⟩

#print axioms XuGap.Compose.charge_energy
#print axioms XuGap.Compose.momentum_sectors
#print axioms XuGap.Compose.real_components
#print axioms XuGap.Compose.same_graph

/-- One conditional conclusion on the physical graded Hilbert space.
Every occurrence of the projected coefficient in the ordinary current
uses the same raised axial current, independent of the orientation flag. -/
theorem Compose.on_sector (W : Type*) [AddCommGroup W] [Module ℂ W]
    (g : Generators m) (φ : Fields m hookTests Λ) (C : Currents φ)
    (q : Charges g φ.grade) (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
    (read : ℝ → V →ₗ[ℂ] Op H)
    (F : ∀ t, ∀ ht : 0 < t, D1.RealSmears M q.cut ht.le)
    (same : ∀ t, ∀ ht : 0 < t, (F t ht).trans = m.tr t ∧ (F t ht).read = read t)
    (test : ∀ t, ∀ ht : 0 < t, ∀ n, (F t ht).test n = encode (a.probe hookTests n))
    (physical : ∀ f : Hook.S, HasCompactSupport f.val → ∀ i,
      D1.tested M (encode f) (polarization M 0 o κ i) =
        (Hook.field C.T C.J (improvement o κ) (Currents.single i f)).act)
    (stress : C.StressLaw) (cons : Hook.Conserved C.T) (cyclic : φ.EnergyCyclic)
    (locality : strong_local φ) (ward : super_local φ q)
    (ν : Measure G) [SFinite ν] [NeZero ν] [ν.IsMulRightInvariant]
    (cov : D2.Covariant μ₀ L amp) (frame : ∀ z, D2.NullFrame L z (freq z))
    (comm : ∀ E, 0 < E → ∀ d i, Commute split.O (D2.charge q.physical q.cut d i E) ∧
      Commute split.N (D2.charge q.physical q.cut d i E))
    (resolution : ∀ᶠ t in lo, Nonempty (D2.Resolution (m.tr t) t))
    (joint : ∀ t, 0 < t → Commute split.N (s.P t) ∧ Commute split.O (s.P t))
    (coneRead : ∀ᶠ t in lo, ∀ n, Nonempty (D2.Read μ₀ freq amp split s.Ω
      (D12.Canonical.family M q.cut read m.tr true n t)))
    {time : Momentum} (he : ‖time‖ = 1)
    (represent :
      let D := D1.values M (D1.fzTensor M κ 0) read o κ
      ∀ i, ∃ (S V : ℝ → Test →ₗ[ℂ] Op H) (b : ℝ) (f : Test → Ops U),
        0 < b ∧ D6.Column (D i) s.Ω S ∧ D6.Column (fun x => adj (D i x)) s.Ω V ∧
        PhysicalWindow s.P (D i) S ∧ MomentumColumn time S ∧
        (∀ r, 0 < r → ∀ a : Test, tsupport (⇑a) ⊆ Metric.ball 0 r →
          local_smear φ (diamond 0 (b*r)) (f a)) ∧
        ScaledRead q.cut s.Ω S V (fun g => (f g).act) (fun g => (f g).dagger.act))
    (μ : H → Measure (ℝ × Spatial))
    (spectral : ∀ d, 0 < d → ∀ v,
      (∫⁻ z in {z : ℝ × Spatial | z.1 ≤ d}, ENNReal.ofReal z.1 ∂μ v) =
        ENNReal.ofReal (⟪v, s.HP d v⟫_ℂ).re)
    (future : ∀ z ∈ jointSupport μ, ‖z.2‖ ≤ z.1)
    (boost : ∀ z ∈ jointSupport μ, ∀ u : ℝ, 0 < u → ∃ p ∈ jointSupport μ,
      p.1 = (u * (z.1 - ‖z.2‖) + (z.1 + ‖z.2‖)/u)/2) :
    from_tests W M m.tr read split.T s.Ω
      (∃ d : ℝ, 0 < d ∧ (∀ i, D1.values M (D1.fzTensor M κ 0) read o κ i (2*d) = 0) ∧
        s.HP d = 0 ∧
        LinearMap.range (s.P d).toLinearMap = Submodule.span ℂ ({(s.Ω:H)} : Set H) ∧
        ∀ z ∈ jointSupport μ, z = 0 ∨ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  obtain ⟨rep,p,K,_,poly⟩ := real_components g C q M o κ a encode read F
    (fun _ ht => (same _ ht).2) test physical
  have sm := smears_scale o κ (smear_of_components rep (fun f _ => C.project (improvement o κ) f))
  have dir := derivative_of_components rep g a (fz_derivative M q.cut F same (D1.fzTensor M κ 0) o κ)
  have dual (t : ℝ) (ht : 0 < t) (x : X) : adj ((m.tr t).L x) = (m.tr t).R x := by
    rw [← (same t ht).1]
    exact (F t ht).dual x
  have nesting (t : ℝ) (ht : 0 < t) (x : X) :=
    reduced s.cut m.unitary m.zero m.add m.right dual ht (show t ≤ 4*t by linarith) x
  have both := ground_generators g
  have data := all_blocks M q.cut m.tr read F same
    (Q := fun _ b => Nonempty (D2.Read μ₀ freq amp split s.Ω b)) coneRead
  refine combine_tests M q.cut m.tr read F same κ split.T s.Ω fun timeSmall => ?_
  refine from_displacement (W := W) (ex := s.external) (π := g.π)
    (R := (net φ q cyclic locality ward).probes 0)
    (Loc := fun r => D3.EvenLocal ((net φ q cyclic locality ward).probes 0 r))
    M q.cut s.Ω 0 read m.tr (D12.Canonical.family M q.cut read m.tr) o hk F same
    (fun t ht n => zero_test M ((F t ht).test n)) (block_laws M q.cut m.tr read F same κ)
    ν cov frame (momentum_sectors q comm) resolution joint data timeSmall
    (fun t ht x => (nesting t ht x).1) (fun t ht x => (nesting t ht x).2)
    (charge_energy q) s.dense both.1 both.2 cons rfl rfl sm (insert_of_components rep a)
    ?_ dir poly (restrict_of_components rep a) D3.measurementCost_nonneg
    (measure φ q cyclic locality ward) (fun _ _ => Iff.rfl) he ?_ φ.word ?_
    (fun _ hd => φ.cyclic_right cyclic hd.le) ?_ ?_ ?_ μ spectral future boost
  · intro i
    exact (Currents.obs_ordinary g stress (improvement o κ) a i).mono
      fun _ h => ordinary_scale (D1.sign o) h
  · intro i
    obtain ⟨S,V,b,f,hb,hS,hV,hw,hm,member,scaled⟩ := represent i
    have h := same_graph φ q cyclic locality ward hb f member
    exact ⟨S,V,b,_,_,hb,hS,hV,hw,hm,h.1,h.2,scaled⟩
  · intro w
    obtain ⟨r,hr⟩ := Currents.word_ordinary g stress w
    exact ⟨r,ordinary_scale (D1.sign o) hr⟩
  · intro d hd
    rw [g.time]
    exact s.vac hd.le
  · intro d hd w
    rw [g.time]
    exact s.ham hd.le (φ.word w)
  · intro v hv
    rw [q.time] at hv
    exact s.unique v hv

#print axioms XuGap.Compose.on_sector
end XuGap

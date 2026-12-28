import SingleGap
import ThreePowers
import PrimitivePower

/-!
# One positive threshold on the whole specified sector

With scalar centering all four single-field powers, the product and
collision estimates, timelike suppression and the threshold follow
from the stated continuum hypotheses. Ψ.Local includes all sixteen
graded graph-corner identities, beyond smooth-core commutation.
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

theorem gap_of_single_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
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
      (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      ∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  obtain ⟨L,hL,tests,N,hN,strict,finish⟩ :=
    gap_from_single_fields g Ψ q loc C M o hk a encode read F same test raw stress div cyclic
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

local notation "lo" => 𝓝[>] (0:ℝ)

theorem gap_of_centered_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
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
        siteWeights T Ψ p l ∧ (Ψ.point (l 0)).form s.Ω s.Ω = 0 ∧
        (Ψ.point (l 3)).block =O[lo] (fun E : ℝ => E^(3:ℝ))) :
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      ∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have fields : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ l : Fin 4 → Λ,
      compactFields (F := Ψ) M R encode v l (companion p) p.w ∧ Ψ.parity (l 1) = true ∧
      spinWeight T (rayAxis p.spinor) (3/2) (Ψ.point (l 1)) := by
    intro L hL p
    obtain ⟨h,_,_,odd,_,_,wt,_⟩ := data L hL p
    exact ⟨_,h,odd,wt.2.1⟩
  apply gap_of_single_fields g Ψ q loc C M o hk a encode read F same test raw stress div cyclic
    variations T unit mul strong motion turn law field R rot v ξ hξ root labels Ω A B I Y E T₀ W J O
    D₀ P S K fp cut X Y₁
  intro L hL p
  obtain ⟨h,exp,par,odd,aux,even,wt,hz,hb⟩ := data L hL p
  obtain ⟨hs,_,ho⟩ := first_three q T unit mul strong motion loc cyclic rot fields hL p h par hz
  exact ⟨h,exp,par,odd,aux,even,wt,hs,ho,hb⟩

theorem gap_of_compact_fields (g : Generators m) (Ψ : PointFamily m Λ) (q : Charges g Ψ.grade)
    (loc : Ψ.Local g q.positive hookTests) (C : Currents (Ψ.build g q.positive hookTests loc))
    (M : PointMultiplet q.physical V τ)
    (o : Bool) {κ : ℝ} (hk : κ ≠ 0) (a : Packet) (encode : Hook.S → τ)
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
        siteWeights T Ψ p l ∧ (Ψ.point (l 0)).form s.Ω s.Ω = 0) :
    ∃ d : ℝ, 0 < d ∧ ((s.Ω:H), (0:H)) ∈ s.G.graph ∧
      (∀ i, D1.values M (D1.fzTensor M κ χ) read o κ i (2*d) = 0) ∧ s.HP d = 0 ∧
      (∀ v : H, s.P d v = ⟪(s.Ω:H),v⟫_ℂ • (s.Ω:H)) ∧
      ∀ z ∈ jointSupport (physicalMeasure m),
        z = 0 ∨ (0 ≤ z.1 ∧ d^2 ≤ z.1^2 - ‖z.2‖^2) := by
  have fields : ∀ L : Finset UniformGradient.Chart, Covered L → ∀ p : Probe L, ∃ l : Fin 4 → Λ,
      compactFields (F := Ψ) M R encode v l (companion p) p.w ∧ Ψ.parity (l 1) = true ∧
      spinWeight T (rayAxis p.spinor) (3/2) (Ψ.point (l 1)) := by
    intro L hL p
    obtain ⟨h,_,_,odd,_,_,wt,_⟩ := data L hL p
    exact ⟨_,h,odd,wt.2.1⟩
  apply gap_of_centered_fields g Ψ q loc C M o hk a encode read F same test raw stress div cyclic
    variations T unit mul strong motion turn law field R rot v ξ hξ root labels Ω A B I Y E T₀ W J O
    D₀ P S K fp cut X Y₁
  intro L hL p
  obtain ⟨h,exp,par,odd,aux,even,wt,hz⟩ := data L hL p
  obtain ⟨_,_,ho⟩ := first_three q T unit mul strong motion loc cyclic rot fields hL p h par hz
  exact ⟨h,exp,par,odd,aux,even,wt,hz,
    primitive_power q T unit mul strong motion loc cyclic variations law p
      (compact_descent rot h) odd even wt ho⟩

#print axioms XuGap.EnergyUnits.gap_of_single_fields
#print axioms XuGap.EnergyUnits.gap_of_centered_fields
#print axioms XuGap.EnergyUnits.gap_of_compact_fields
end EnergyUnits
end XuGap

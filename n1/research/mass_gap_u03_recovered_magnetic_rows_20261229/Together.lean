import Recovered.Retained

/-! One late scale, before the field, width, depth, tower, microscopic column or comparison test. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config linkMeasure)
open XuGap.MagneticFock947
open Filter Topology MeasureTheory
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualStationaryReflectedGraphRegistration948
open XuGap.ActualMagneticGraphProjector
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {p : PatchChoice} {S : MagneticScales} {d : Caps}
variable {a r J D e W b : ℝ} {U V : Config S.n}
variable {t : Scale p S d a r J D e W} {z : Table d S.n a}
variable {q : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4)}
variable {h : V ∈ patch 1 ((S.n:ℝ)⁻¹^2)}
open XuGap.NativePTransitions947 (Mat)
open scoped Matrix.L2OpNorm
variable {G B β : ℝ}
variable {g : Law p.s S d} {k : ℕ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {L : Micro S} {δ η : ℝ}
variable {Y : Readings t z g k} {T : Chain L.side S.n}
variable {ρ σ θ : ℝ}
variable {x₀ : Sight p} {ε : ℝ} {f₁ f₂ : C(UnitBox,ℝ)}

structure Simultaneous (x₀ : Sight p) (f₁ f₂ : C(UnitBox,ℝ)) (ε : ℝ) (S : MagneticScales)
    (d : Caps) (a r J D e W : ℝ) : Prop where
  scale : Scale p S d a r J D e W
  collar : radius p.s*(S.n:ℝ)⁻¹^2 ≤ 1/960
  magnetic : ∀ z : Table d S.n a, ∀ U ∈ region p S, ∀ k : ℕ,
    delivered p x₀ f₁ f₂ ε (exponent a) U k z.rows ∧ both z.rows z.action p.s a U
  vacuum : ∀ z : Table d S.n a, ∀ V ∈ ball S,
    estimated z.rows z.action V (exponent a) (4*(S.n:ℝ)⁻¹^2) ∧
      stable z.action V (d.scalar*4^2)

theorem common_time (x₀ : Sight p) (f₁ f₂ : C(UnitBox,ℝ)) (d : Caps) (B J : ℝ)
    (u : 0 < ε) (ha : 0 < a) (hr : 0 < r) (hD : 0 ≤ D) (hW : 0 ≤ W)
    {f : ℝ → ℝ} (pe : ∀ᶠ x in atTop, 0 ≤ f x) (he : Tendsto f atTop (𝓝 0)) :
    ∀ᶠ x : ℝ in atTop, ∀ i : ℕ, ((32*3^i:ℕ):ℝ) ≤ B*blockRadius x →
      ∀ S : MagneticScales, S.x = x → S.n = 32*3^i*3^(periodIndex x i) → S.c ≤ p.c →
        Simultaneous x₀ f₁ f₂ ε S d a r J D (f x) W := by
  obtain ⟨L,b⟩ := limit_tower x₀ d f₁ f₂ u
  filter_upwards [scale_late p d B J ha hr hD hW pe he,collar_late p B,period_delay B L]
    with x h v y
  intro i j S e l c
  have t := h i j S e l c
  refine ⟨t,v i j S l,?_,fun z _ q => positive_flat z.support z.conjugate t.late q⟩
  intro z U q k
  have q₀ : U ∈ patch (reference p.s.ε S.n) ((S.n:ℝ)⁻¹^4) := q
  let r := support_carries z.support (single_of_double t.late)
  exact ⟨b i (periodIndex x i) (y i j).le S.n l U q₀ k z.depth z.rows _ r
    (z.reality U (weighted_reading r q₀).1),constant_patch q₀ z.support z.conjugate t.late⟩

#print axioms XuGap.MagneticGrid.Recovered.Simultaneous
#print axioms XuGap.MagneticGrid.Recovered.common_time

end XuGap.MagneticGrid.Recovered
end

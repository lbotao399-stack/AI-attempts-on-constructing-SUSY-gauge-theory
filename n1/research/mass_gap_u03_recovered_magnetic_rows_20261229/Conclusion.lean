import Recovered.Together

/-! Physical output, original positive projection, fieldwise read limit and two microscopic integrals in one construction. -/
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

theorem choice : ∃ p : PatchChoice, Nonempty (Sight p) := by
  obtain ⟨p⟩ := patch_choice
  exact ⟨p,fixed_sight p⟩

theorem output_on_patch (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (z : Table d S.n a) (k : ℕ) (q : U ∈ region p S)
    {M : Type} {E : Chart S.n M} (V : Data E U) (v : agrees z.rows V) :
    z.rows.read U = V.formula ∧
    (pairBand s.scale z q k).F = physicalGraph k U V.formula ∧
    identifies p (historyPrice p.s d) x₀.left x₀.right f₁ f₂ ε U k V.formula ∧
    stable z.action U (d.scalar * markPrice p.s ^ 2) := by
  obtain ⟨w,b⟩ := s.magnetic z U q k
  have h := actual_formula v w.1
  exact ⟨h,(pair_band s.scale z q k).2.1.trans (congrArg (physicalGraph k U) h),
    h ▸ w.2.2.2.2.2,b.2.1⟩

theorem original_columns (s : Simultaneous x₀ f₁ f₂ ε S d a r J D e W)
    (z : Table d S.n a) (g : Law p.s S d) (k : ℕ) (L : Micro S) (T : Chain L.side S.n)
    (pair : comparison (linkMeasure S.n) (region p S) (readPair s.scale z g k)
      (atTerminal T (L.pair (3^p.j))) ρ δ)
    (vac : comparison (linkMeasure S.n) (ball S) (readEmpty s.scale z g k)
      (atTerminal T L.vac) σ η)
    (h : θ < ρ) (u : δ ≤ θ * pairPriceFloor s.scale.pair) (v : η < σ * vacuumPriceFloor S) :
    0 < L.vac.integral ∧ 0 < (L.pair (3^p.j)).integral ∧
    0 < (ρ*pairPriceFloor s.scale.pair-δ)/explicitCeiling L ∧
    (ρ*pairPriceFloor s.scale.pair-δ)/explicitCeiling L ≤ L.quotient (3^p.j) ∧
    (L.vac.compensated ≤ S.upper →
      0 < (ρ-θ)*quotientBound S ∧ (ρ-θ)*quotientBound S ≤ L.quotient (3^p.j)) := by
  have c : Compared s.scale z g k L T ρ σ δ η := ⟨s.collar,pair,vac⟩
  obtain ⟨l,b,m,n⟩ := finite_ratio c
    (u.trans_lt (mul_lt_mul_of_pos_right h (pair_price_positive _))) v (elementary_bound L)
  exact ⟨l,b,m,n,retained_fraction c h u v⟩

#print axioms XuGap.MagneticGrid.Recovered.choice
#print axioms XuGap.MagneticGrid.Recovered.output_on_patch
#print axioms XuGap.MagneticGrid.Recovered.original_columns

end XuGap.MagneticGrid.Recovered
end

import WilsonPatch.Integrals

/-!
# The original Pfaffian, ordered four-row source and normalized separated probes
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable (r : Reference) (b : Micro S)

theorem microscopic_after :
    ∃ L : ℕ, ∀ {S : MagneticScales}, 4 ∣ S.n → ∀ b : Micro S, L ≤ b.k*b.N →
      Ready r b.side := by
  obtain ⟨L,g⟩ := ready_after r.p.s (fineCost*r.p.D)
  obtain ⟨M,h⟩ := flat_after
  obtain ⟨N,u⟩ := late r.c r.D
  obtain ⟨P,v⟩ := late r.c 4
  obtain ⟨a,q⟩ := pow_unbounded_of_one_lt (L+M+N+P) (by decide : 1<(3:ℕ))
  refine ⟨max a r.p.j,?_⟩
  intro S side w e
  obtain ⟨l,p⟩ := side
  have d : 3^a ≤ (3:ℕ)^(w.k*w.N) := Nat.pow_le_pow_right (by decide) (by omega)
  have f : w.side = S.n * 3^(w.k*w.N) := by rw [Micro.side,Micro.L,pow_mul]
  have t : L+M+N+P ≤ w.side := by
    rw [f]
    exact q.le.trans (d.trans (Nat.le_mul_of_pos_left _ S.hn))
  have even : Even w.side := by
    rw [f,p]
    exact ⟨2*l*3^(w.k*w.N),by ring⟩
  refine ⟨even,g _ (by omega) (l*3^(w.k*w.N-r.p.j)) _ ?_ r.p.probes,
    h _ (by omega),u _ (by omega),v _ (by omega)⟩
  rw [f,p,←mul_assoc 4 l,mul_assoc (4*l),←pow_add,Nat.sub_add_cancel (by omega)]

def probeDensity (b : Micro S) (K : ℕ) :=
  sourceDensity b (gridProbe b.side 0 K) (gridProbe b.side Real.pi K)

structure Original (r : Reference) (b : Micro S) : Prop where
  spacing : (b.side:ℝ)*b.spacing = S.period
  mass : b.mass = S.a^4*S.h⁻¹^2/((b.L:ℝ)^b.N * ∏ j, b.eigenvalue j)
  vacuum : Integrable (pfDensity b) (linkMeasure b.side)
  marked : Integrable (probeDensity b (3^r.p.j)) (linkMeasure b.side)
  disjoint : ∀ A, pfDensity b A * probeDensity b (3^r.p.j) A = 0
  denominator : (∫ A, pfDensity b A ∂linkMeasure b.side) = (b.vac.integral:ℂ)
  numerator : (∫ A, probeDensity b (3^r.p.j) A ∂linkMeasure b.side) =
    ((b.pair (3^r.p.j)).integral:ℂ)
  normalized : normalizedMass b (unitProbe (3^r.p.j) 0) (unitProbe (3^r.p.j) Real.pi) =
    (b.quotient (3^r.p.j):ℂ)
  vacuum_pos : 0 < b.vac.integral
  marked_pos : 0 < (b.pair (3^r.p.j)).integral
  ratio : 0 < quotientFloor r b ∧ quotientFloor r b ≤ b.quotient (3^r.p.j) ∧
    b.quotient (3^r.p.j) ≤ quotientCeiling r b

theorem original (a : Ready r b.side) : Original r b := by
  obtain ⟨v,w⟩ := pf_integrable b a.even
  obtain ⟨u,x⟩ := source_integral b a.even (3^r.p.j)
  exact ⟨micro_period b,(micro_mass b).1,v,u,magnetic_zeros b a.even _,w,x,
    normalized_probes b a.even _,vacuum_positive r b a,pair_positive r b a,
    quotient_floor_pos r b,quotient_bounds r b a⟩

local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩

theorem chain_bounds (a : Ready r b.side) (z : Chain b.side S.n) :
    0 < (∫ V, atTerminal z b.vac V ∂linkMeasure S.n) ∧
    quotientFloor r b ≤ (∫ V, atTerminal z (b.pair (3^r.p.j)) V ∂linkMeasure S.n) /
      (∫ V, atTerminal z b.vac V ∂linkMeasure S.n) := by
  rw [terminal_original,terminal_original,micro_quotient]
  exact ⟨mul_pos (Real.exp_pos _) (vacuum_positive r b a),(quotient_bounds r b a).1⟩

#print axioms XuGap.MagneticGrid.WilsonPatch.microscopic_after
#print axioms XuGap.MagneticGrid.WilsonPatch.probeDensity
#print axioms XuGap.MagneticGrid.WilsonPatch.Original
#print axioms XuGap.MagneticGrid.WilsonPatch.original
#print axioms XuGap.MagneticGrid.WilsonPatch.chain_bounds

end XuGap.MagneticGrid.WilsonPatch

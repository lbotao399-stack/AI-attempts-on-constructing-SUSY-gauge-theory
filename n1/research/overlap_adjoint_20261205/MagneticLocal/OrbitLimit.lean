import OrbitRows

/-!
# Convergence in the physical filter from the finite tests in iterated order
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open Filter Topology MeasureTheory Matrix Module Submodule
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Config linkMeasure Site Op)
open XuGap.MagneticMixedDerivatives947 (MagCoord)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000

variable {m n k : ℕ} [NeZero n] [NeZero m]
variable {σ : HistoryScale} {t : PrimaryHistory}
variable {S : MagneticScales} {p : PatchChoice} {W R J r e : ℝ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
variable {v : Chosen p S σ.provider.ceiling σ.provider.a r J R e}
variable {w : VacuumTime S σ.provider.ceiling σ.provider.a r W}
variable {U V : Config S.n} {b : Micro S} {d : ℝ}
local instance (b : Micro S) : NeZero b.side := ⟨(micro_side b).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {a : 2 < m} {i j : FlatSite m}

variable {G E F Y I J₀ α : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y] {l : Filter α}
    {P : Separated I E} {Q : Separated J₀ F}
    {M : MovingProbes P l} {N : MovingProbes Q l}
    {R₀ : NeutralRing G E F Y} {m₀ : E →ₗ[ℂ] ℂ}

variable {ι : Type*} {s : Filter ι} {z : ι → ℂ}
variable {T : OrbitIdentity R₀ Q m₀} {A : TestRows M} {B : TestRows N}

variable (H : OrbitRows T A B s z)

theorem OrbitRows.residual (k : Fin T.size) :
    Tendsto (fun y : α × ι => orbitTest R₀ Q m₀ (T.turn k) (T.test k)
      (H.contact y.1,z y.2)) (l.curry s) (𝓝 0) := by
  have fst : Tendsto (@Prod.fst α ι) (l.curry s) l :=
    tendsto_fst.mono_left Filter.curry_le_prod
  cases hk : T.test k with
  | none =>
    have u := ((m₀.continuous_of_finiteDimensional.tendsto _).comp (H.align k hk)).comp fst
    have w := (H.periodic k hk).add u
    simp only [Function.comp_def,map_sub,map_zero,add_zero,sub_add_sub_cancel] at w
    exact w
  | some j =>
    have u := H.close k (by simp [hk])
    have w := (((Q.eval j).continuous_of_finiteDimensional.tendsto _).comp u).comp fst
    rw [map_zero] at w
    exact w

include H in
theorem OrbitRows.limit [l.NeBot] : Tendsto z s (𝓝 0) := by
  have h := T.converges (fun y : α × ι => H.contact y.1) (fun y => z y.2) H.residual
  intro S hS
  obtain ⟨_,u⟩ := (Filter.mem_curry_iff.mp (h hS)).exists
  exact u

theorem choose_orbit [l.NeBot] [MeasurableMul G] [NormedSpace ℝ E] [NormedSpace ℝ F]
    (R₀ : NeutralRing G E F Y) (M : MovingProbes P l) (N : MovingProbes Q l)
    (m₀ : E →ₗ[ℂ] ℂ) (shells : ∀ y, Nonempty (ClosedShell M (R₀.b y) m₀)) :
    ∃ (T : OrbitIdentity R₀ Q m₀) (A : TestRows M) (B : TestRows N),
      ∀ (s : Filter ι) (z : ι → ℂ), Nonempty (OrbitRows T A B s z) → Tendsto z s (𝓝 0) := by
  obtain ⟨T⟩ := finite_orbit R₀ Q m₀ (periodic_variation shells)
  exact ⟨T,(test_rows M).some,(test_rows N).some,fun _ _ h => h.some.limit⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.OrbitRows.residual
#print axioms XuGap.MagneticGrid.OrbitRows.limit
#print axioms XuGap.MagneticGrid.choose_orbit

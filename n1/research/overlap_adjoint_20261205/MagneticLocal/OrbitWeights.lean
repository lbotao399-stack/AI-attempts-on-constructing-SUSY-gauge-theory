import FiniteOrbit

/-!
# Complex weights, absolute error and a moving scalar with no prescribed limit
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

variable (T : OrbitIdentity R₀ Q m₀)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem OrbitIdentity.unit :
    ∑ k, (if (T.test k).isNone then T.coeff k else 0) = 1 := by
  refine (Finset.sum_congr rfl ?_).trans (T.recover 0 1)
  intro k _
  cases T.test k <;> simp [orbitTest]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem OrbitIdentity.error (x : E) (z : ℂ) (δ : Fin T.size → ℝ)
    (h : ∀ k, ‖orbitTest R₀ Q m₀ (T.turn k) (T.test k) (x,z)‖ ≤ δ k) :
    ‖z‖ ≤ ∑ k, ‖T.coeff k‖ * δ k := by
  refine (congrArg norm (T.recover x z).symm).trans_le ((norm_sum_le _ _).trans ?_)
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h k) (norm_nonneg _)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem OrbitIdentity.converges (x : α → E) (z : α → ℂ)
    (h : ∀ k, Tendsto (fun r => orbitTest R₀ Q m₀ (T.turn k) (T.test k) (x r,z r))
      l (𝓝 0)) : Tendsto z l (𝓝 0) := by
  have a := tendsto_finset_sum Finset.univ fun k _ => (h k).const_mul (T.coeff k)
  simp only [T.recover,mul_zero,Finset.sum_const_zero] at a
  exact a

structure TestRows (M : MovingProbes P l) where
  indices : Finset I
  C : ℝ
  pos : 0 < C
  stable : ∀ᶠ r in l, ∀ x, ‖x‖ ≤ C * ‖M.rows indices r x‖

theorem test_rows (M : MovingProbes P l) : Nonempty (TestRows M) := by
  obtain ⟨s,c,p,h⟩ := M.stable
  exact ⟨s,c,p,h⟩

theorem TestRows.zero (s : TestRows M) {x : α → E}
    (h : ∀ i ∈ s.indices, Tendsto (fun r => M.read r i (x r)) l (𝓝 0)) :
    Tendsto x l (𝓝 0) := by
  have hr : Tendsto (fun r => M.rows s.indices r (x r)) l (𝓝 0) :=
    tendsto_pi_nhds.mpr (fun i => h i i.property)
  refine squeeze_zero_norm' (s.stable.mono fun r a => a (x r)) ?_
  simpa only [norm_zero,mul_zero] using hr.norm.const_mul s.C

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.OrbitIdentity.unit
#print axioms XuGap.MagneticGrid.OrbitIdentity.error
#print axioms XuGap.MagneticGrid.OrbitIdentity.converges
#print axioms XuGap.MagneticGrid.test_rows
#print axioms XuGap.MagneticGrid.TestRows.zero

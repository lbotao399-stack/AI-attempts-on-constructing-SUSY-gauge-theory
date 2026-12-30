import Calibration.Readings

/-! Pair tests use one real reciprocal coefficient per pair, precision and lower cutoff. Each of the two samples can be taken at its own radius. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.Calibration

set_option maxHeartbeats 600000

open XuGap.VacuumStress
open NativeSchwartz VacuumTests

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι} {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F}
variable {K : TensorBasis V} {z : ℕ → Momentum} {D : ℕ → H →L[ℂ] H}

def pairs (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (D : ℕ → H →L[ℂ] H) : Prop :=
  ∀ i j : Test K, ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ l : ℝ, ∃ n ≥ N, ∃ m ≥ N,
    ‖D n (entry C l⁻¹ K z i n)‖ < ε ∧ ‖D m (entry C l⁻¹ K z j m)‖ < ε

def follows (C : MultipletChart Z F) (K : TensorBasis V) (z : ℕ → Momentum)
    (D : ℕ → H →L[ℂ] H) (i : Test K) (l : ℕ → ℝ) (n : ℕ → ℕ) : Prop :=
  Tendsto n atTop atTop ∧
    Tendsto (fun p => D (n p) (entry C (l p)⁻¹ K z i (n p))) atTop (𝓝 0)

theorem extract (h : pairs C K z D) (i j : Test K) :
    ∃ (l : ℕ → ℝ) (n m : ℕ → ℕ), follows C K z D i l n ∧ follows C K z D j l m := by
  choose l n hn m hm a b using
    (fun N : ℕ => h i j (1/((N:ℝ)+1)) (by positivity) N)
  exact ⟨l,n,m,⟨tendsto_atTop_mono hn tendsto_id,
    squeeze_zero_norm (fun p => (a p).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩,
    ⟨tendsto_atTop_mono hm tendsto_id,
    squeeze_zero_norm (fun p => (b p).le) tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩

theorem exact_pairs {κ : ℝ}
    (h : ∀ i : Test K, ∀ᶠ n in atTop, entry C κ K z i n = 0) : pairs C K z D := by
  intro i j ε hε N
  obtain ⟨n,hn,hi,hj⟩ := ((eventually_ge_atTop N).and ((h i).and (h j))).exists
  refine ⟨κ⁻¹,n,hn,n,hn,?_⟩
  simpa only [inv_inv,hi,hj,map_zero,norm_zero] using And.intro hε hε

#print axioms XuGap.Calibration.pairs
#print axioms XuGap.Calibration.follows
#print axioms XuGap.Calibration.extract
#print axioms XuGap.Calibration.exact_pairs

end XuGap.Calibration

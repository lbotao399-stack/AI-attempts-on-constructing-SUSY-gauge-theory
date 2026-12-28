import ChartLimits

/-!
# Physical-volume test of the periodic mollification on two short profiles
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {x W R J r C a e : ℝ} {p : PatchChoice}
variable {v : Chosen p S C a r J R e} {w : VacuumTime S C a r W}
variable {b : Micro S} {z : Chain b.side S.n}
variable {A : Boxes S} {d : ℝ} {l : ℕ → ℕ} (L : OrderedBoxes v w d A l)

open Real
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} (c : Cover ρ)
variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l₀ : Filter α} {P : Separated I E} {M : MovingProbes P l₀}
    {ι : Type*} {ν : Filter ι} {k : ι → MagCoord × MagCoord → ℂ} [l₀.NeBot]
    (D : LocalReadings L c) (h : CoverMotion M ν k)
def probeIntegral (S : MagneticScales) (f g : MagCoord → ℝ) (k : MagCoord × MagCoord → ℂ) :=
  ((S.period^8:ℝ):ℂ) * ∫ x in Set.Icc (0:MagCoord) 1, (f x:ℂ) *
    ∫ y in Set.Icc (0:MagCoord) 1, (g y:ℂ) * k (x,y)

theorem probe_mass (S : MagneticScales) (f g : MagCoord → ℝ)
    (k : MagCoord × MagCoord → ℂ) {u : ℂ}
    (b : ∀ z ∈ supportUnit f ×ˢ supportUnit g, k z = u) :
    probeIntegral S f g k = u * (↑(profileMass S f * profileMass S g):ℂ) := by
  have e : probeIntegral S f g k = probeIntegral S f g (fun _ => u) := by
    unfold probeIntegral
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    by_cases a : f x = 0
    · simp [a]
    apply congrArg (fun w : ℂ => (f x:ℂ) * w)
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    by_cases d : g y = 0
    · simp [d]
    exact congrArg (fun t : ℂ => (g y:ℂ) * t) (b (x,y)
      ⟨subset_closure ⟨hx,a⟩,subset_closure ⟨hy,d⟩⟩)
  rw [e]
  unfold probeIntegral profileMass
  simp only [integral_mul_const,integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

def Cover.smeared (c : Cover ρ) (S : MagneticScales) (K : ℕ)
    (k : MagCoord × MagCoord → ℂ) (t : c.centers × c.centers) :=
  probeIntegral S (c.localProbe K 0 t.1.val) (c.localProbe K π t.2.val) k

theorem assembled_integral (S : MagneticScales) (K : ℕ)
    (k : MagCoord × MagCoord → ℂ) {u : ℂ} (h : ∀ z ∈ activePair K, k z = u) :
    (∑ t, c.smeared S K k t) = fixedIntegral S K k := by
  rw [fixed_mass S K k h,←local_complex_mass c K S u,←chart_sum c
    (fun x y => u * (↑(profileMass S (c.localProbe K 0 x) *
      profileMass S (c.localProbe K π y)):ℂ))]
  apply sum_congr rfl
  intro t _
  exact probe_mass _ _ _ _ fun z hz =>
    h z ⟨local_inside c K _ _ hz.1,local_inside c K _ _ hz.2⟩

include h in
theorem from_small_tests
    (tests : ∀ t, Tendsto (fun i => c.smeared S (3^p.j) (k i) t) ν (𝓝 (D.out t))) :
    Tendsto (fun i => fixedIntegral S (3^p.j) (k i)) ν (𝓝 (L.value:ℂ)) := by
  rw [←local_outer_sum L c D]
  apply (tendsto_finset_sum univ (fun t _ => tests t)).congr'
  obtain ⟨z,hz⟩ := offPeriods_connected.nonempty
  filter_upwards [constant_compact h hz (active_compact _) (active_away (3^p.j))] with i hi
  exact assembled_integral c _ _ _ hi

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.probe_mass
#print axioms XuGap.MagneticGrid.assembled_integral
#print axioms XuGap.MagneticGrid.from_small_tests

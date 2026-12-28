import MeshTransfer

/-!
# The signed real profile span, including tests of zero integral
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
set_option synthInstance.maxHeartbeats 200000
open Metric
open scoped Classical
variable {f g : MagCoord → ℝ} {z₀ : MagCoord × MagCoord}
    {k : ℕ → MagCoord × MagCoord → ℂ}

variable {I E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {l₀ : Filter α} {P : Separated I E} {M : MovingProbes P l₀}
    [l₀.NeBot] (a₀ : CoverMotion M atTop k) (T : AtCenters L k) (hz : z₀ ∈ offPeriods)
    (U : Sampler f) (V : Sampler g) (sep : tsupport f ×ˢ tsupport g ⊆ offPeriods)
def halfProbe (f : MagCoord → ℝ) (x : MagCoord) := max (f x) 0

theorem half_profile (f : MagCoord → ℝ) :
    f = halfProbe f - halfProbe (-f) := by
  funext u
  simp only [Pi.sub_apply,Pi.neg_apply,halfProbe]
  rcases le_total 0 (f u) with a | a
  · rw [max_eq_left a,max_eq_right (neg_nonpos.mpr a),sub_zero]
  rw [max_eq_right a,max_eq_left (neg_nonneg.mpr a),zero_sub,neg_neg]

theorem half_cont (c : Continuous f) : Continuous (halfProbe f) := c.max continuous_const

theorem half_periodic (p : isPeriodic f) : isPeriodic (halfProbe f) := by
  intro x k
  rw [halfProbe,p]
  rfl

theorem half_support (f : MagCoord → ℝ) :
    tsupport (halfProbe f) ⊆ tsupport f ∧ tsupport (halfProbe (-f)) ⊆ tsupport f := by
  constructor <;> apply closure_mono <;> intro x h e
  · exact h (by simp [halfProbe,show f x = 0 from e])
  exact h (by simp [halfProbe,show f x = 0 from e])

theorem half_mass (S : MagneticScales) (c : Continuous f) :
    profileMass S f = profileMass S (halfProbe f) - profileMass S (halfProbe (-f)) := by
  unfold profileMass
  rw [←mul_sub,←integral_sub ((half_cont c).continuousOn.integrableOn_compact isCompact_Icc)
    ((half_cont (f:=-f) c.neg).continuousOn.integrableOn_compact isCompact_Icc)]
  exact congrArg (fun f => S.period^4 * ∫ x in Set.Icc (0:MagCoord) 1, f x) (half_profile f)

theorem half_column (b : Micro S) (f : MagCoord → ℝ) :
    rawMass b f = rawMass b (halfProbe f) - rawMass b (halfProbe (-f)) :=
  (congrArg (rawMass b) (half_profile f)).trans (raw_sub _ _ _)

include a₀ T sep in
theorem transferred_second (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) (hf : ∀ x, 0 ≤ f x) :
    Tendsto (fun t => rawRead (L.stage t) (rawMass (L.stage t) f) (rawMass (L.stage t) g))
      inOrder (𝓝 (↑(L.value / profiles S (3^p.j) * (profileMass S f * profileMass S g)):ℂ)) := by
  have ha : isPeriodic (-g) := fun x y => congrArg Neg.neg (pg x y)
  have d₁ : tsupport f ×ˢ tsupport (halfProbe g) ⊆ offPeriods :=
    fun _ h => sep ⟨h.1,(half_support g).1 h.2⟩
  have d₂ : tsupport f ×ˢ tsupport (halfProbe (-g)) ⊆ offPeriods :=
    fun _ h => sep ⟨h.1,(half_support g).2 h.2⟩
  have u := transferred_complex L a₀ T d₁ cf (half_cont cg) pf (half_periodic pg) hf (fun _ => le_max_right _ _)
  have q := transferred_complex L a₀ T d₂ cf (half_cont cg.neg) pf (half_periodic ha) hf (fun _ => le_max_right _ _)
  rw [half_mass S cg,mul_sub,mul_sub,Complex.ofReal_sub]
  apply (u.sub q).congr'
  filter_upwards with t
  rw [half_column _ g,_root_.map_sub (rawRead (L.stage t) (rawMass (L.stage t) f))]

include a₀ T sep in
theorem transferred_signed (cf : Continuous f) (cg : Continuous g) (pf : isPeriodic f)
    (pg : isPeriodic g) :
    Tendsto (fun t => rawRead (L.stage t) (rawMass (L.stage t) f) (rawMass (L.stage t) g))
      inOrder (𝓝 (↑(L.value / profiles S (3^p.j) * (profileMass S f * profileMass S g)):ℂ)) := by
  have ha : isPeriodic (-f) := fun x y => congrArg Neg.neg (pf x y)
  have d₁ : tsupport (halfProbe f) ×ˢ tsupport g ⊆ offPeriods :=
    fun _ h => sep ⟨(half_support f).1 h.1,h.2⟩
  have d₂ : tsupport (halfProbe (-f)) ×ˢ tsupport g ⊆ offPeriods :=
    fun _ h => sep ⟨(half_support f).2 h.1,h.2⟩
  have u := transferred_second L a₀ T d₁ (half_cont cf) cg (half_periodic pf) pg (fun _ => le_max_right _ _)
  have q := transferred_second L a₀ T d₂ (half_cont cf.neg) cg (half_periodic ha) pg (fun _ => le_max_right _ _)
  rw [half_mass S cf,sub_mul,mul_sub,Complex.ofReal_sub]
  apply (u.sub q).congr'
  filter_upwards with t
  rw [half_column _ f,_root_.map_sub (rawRead (L.stage t)),LinearMap.sub_apply]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.half_profile
#print axioms XuGap.MagneticGrid.half_cont
#print axioms XuGap.MagneticGrid.half_periodic
#print axioms XuGap.MagneticGrid.half_support
#print axioms XuGap.MagneticGrid.half_mass
#print axioms XuGap.MagneticGrid.half_column
#print axioms XuGap.MagneticGrid.transferred_second
#print axioms XuGap.MagneticGrid.transferred_signed

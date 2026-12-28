import NeutralPart
import XuGap.CollisionDescent

/-!
# Construct the scalar angular word and a single local primitive

The error hypothesis concerns separated probes before taking finite parts.
All rotations, fields and observer readings use one centered coefficient.
-/
noncomputable section
open MeasureTheory Filter Topology Set
namespace XuGap
namespace EnergyUnits

variable {G E F Y I J : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup Y] [Module ℂ Y]
    {P : Separated I E} {Q : Separated J F}
    {M : MovingProbes P (atTop : Filter ℝ)} {N : MovingProbes Q (atTop : Filter ℝ)}
    {R : NeutralRing G E F Y} {m : E →ₗ[ℂ] ℂ} {ξ ξP : ℂ}
    (C : PeriodicComparison R M N m ξ ξP) (fp : FinitePart)

variable {V Z H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
    {T : Separated H V} (e : V) (i : E →ₗ[ℂ] V) (a : H → ℝ → ℂ)

variable [NormedSpace ℝ E]

def mean_error : Prop :=
  ∀ j, Tendsto (fun t => a j t - T.eval j (ξ • e + i (R.average (C.d t)))) atTop (𝓝 0)

variable (error : mean_error (T := T) C e i a)

def mean_word (error : mean_error (T := T) C e i a) : AngularWord T Unit where
  n := Module.finrank ℂ E + 1
  c := Fin.cons (fun _ => ξ) (fun k t => (Module.finBasis ℂ E).repr (R.average (C.d t)) k)
  field _ := Fin.cons e (fun k => i (Module.finBasis ℂ E k))
  test _ := a
  rem _ j := by
    apply (error j).congr'
    filter_upwards with t
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,map_add,map_smul]
    congr 2
    have h := congrArg ((T.eval j).comp i) ((Module.finBasis ℂ E).sum_repr (R.average (C.d t)))
    simpa only [map_sum,map_smul,LinearMap.comp_apply] using h.symm

variable [MeasurableMul G] [NormedSpace ℝ F]

omit [MeasurableMul G] [NormedSpace ℝ F] [FiniteDimensional ℂ F] in
theorem mean_field {x : E}
    (h : fp.HasValue (fun t => R.average (C.d t)) x) :
    (mean_word C e i a error).part fp () = ξ • e + i x := by
  apply T.detects
  intro j
  rw [← AngularWord.test_part]
  have r := fp.limit (error j)
  let l : E →L[ℂ] ℂ := ⟨(T.eval j).comp i, ((T.eval j).comp i).continuous_of_finiteDimensional⟩
  rw [← Pi.sub_def,map_sub,sub_eq_zero] at r
  change fp.value (a j) = T.eval j (ξ • e + i x)
  rw [r]
  simp only [map_add]
  rw [← Pi.add_def,map_add,fp.limit tendsto_const_nhds]
  congr 1
  exact h l

theorem mean_primitive (S : DottedSpin V Z) (j : Y →ₗ[ℂ] V)
    (charge : ∀ y, i (R.b y) = S.q (j y)) :
    ∃ y, (mean_word C e i a error).part fp () - ξ • e = S.q (j y) := by
  obtain ⟨y,hy⟩ := exact_part C fp
  exact ⟨y, by rw [mean_field C fp e i a error hy,add_sub_cancel_left,charge]⟩

#print axioms XuGap.EnergyUnits.mean_field
#print axioms XuGap.EnergyUnits.mean_primitive
end EnergyUnits
end XuGap

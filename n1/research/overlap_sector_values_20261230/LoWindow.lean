import LoFirstClaim

/-!
# Elementary integral identities for a real moving window
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LorentzFirst
variable {T : Theory} {G : ℝ → T.H}

def segment (T : Theory) (G : ℝ → T.H) (b : ℝ) (x : ℝ) : T.H :=
  ∫ t in x..x+b, G t

theorem segment_deriv (c : Continuous G) (b x : ℝ) :
    HasDerivAt (segment T G b) (G (x+b) - G x) x := by
  let P := fun s => ∫ t in (0:ℝ)..s, G t
  have d (s : ℝ) : HasDerivAt P (G s) s :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have f : segment T G b = fun y => P (y+b) - P y := by
    funext y
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)
  rw [f]
  have k := (d (x+b)).scomp x ((hasDerivAt_id' x).add_const b)
  simpa only [Function.comp_def,one_smul] using k.sub (d x)

theorem in_range {x b δ : ℝ} (hx : |x| < δ/2) (hb : b ∈ Ioo 0 (δ/2)) :
    ∀ t ∈ uIcc x (x+b), |t| < δ := by
  rw [Set.uIcc_of_le (by linarith [hb.1])]
  intro t ht
  rw [abs_lt] at hx ⊢
  constructor <;> linarith [ht.1,ht.2,hb.2]

theorem segment_read (c : Continuous G) (z : T.H) (x b : ℝ) :
    ∫ t in x..x+b, ⟪z,G t⟫_ℂ = ⟪z,segment T G b x⟫_ℂ :=
  (innerSL ℂ z).intervalIntegral_comp_comm (c.intervalIntegrable _ _)

#print axioms LorentzFirst.segment
#print axioms LorentzFirst.segment_deriv
#print axioms LorentzFirst.in_range
#print axioms LorentzFirst.segment_read
end LorentzFirst

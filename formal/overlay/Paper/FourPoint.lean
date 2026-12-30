import Paper.PositiveReading

/-! # Four bilinears in the actual massless expectation

This is the full four-point function at finite lattice spacing.
No connected part is subtracted. A simultaneous large-plaquette
indicator may be included on the fine grid. -/

namespace Paper.PairFlip
open Matrix Filter Retained
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

def four (y z t u : Lattice N) (U : GaugeField (N*2)) : Grassmann N :=
  latticeField y U (.bilinear true) * latticeField z U (.bilinear true) *
    (latticeField t U (.bilinear false) * latticeField u U (.bilinear false))

variable {y z t u : Lattice N} (a : y≠z) (b : t≠u)
include a b

lemma four_nonneg (cut : Lattice N) (V : GaugeField N) (h : Regular V) (U : GaugeField (N*2)) :
    0 ≤ berezin (gaussian (onSpin chargeConj * overlap cut V) * four y z t u U) /
      massIntegral N := by
  let x : Fin 4 → Lattice N × Bool := ![(y,true),(z,true),(t,false),(u,false)]
  have hx : Function.Injective x := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [x,a,b,Ne.symm a,Ne.symm b]
  have q := weight cut V h x hx U
  simp only [reading,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] at q
  rw [four,mul_assoc]
  exact q

/-- Positivity for arbitrary positions with the two left sites distinct
and the two right sites distinct. -/
theorem four_positive (β : ℝ) (hc : IsCutoff c) :
    0 < expectation β c (four y z t u) := by
  let cut := opposite N
  obtain ⟨W,e,p⟩ := (positive_iff _ _).mp (FlatMode.positive cut β hc)
  have q : berezin (gaussian (onSpin chargeConj * overlap cut (fermionLinks W)) *
      four y z t u W) ≠ 0 := by
    rw [e]
    exact (FlatMode.four cut cut W y z t u).2
  have r := expectation_pos β hc (four y z t u W) (fun V h => four_nonneg a b cut V h W)
    (fun _ => 1) (fun _ => zero_le_one) (tame_const _) p continuousAt_const one_pos q
  simp only [Complex.ofReal_one,one_smul] at r
  exact r

/-- A large fine plaquette at a prescribed site and orientation.
The threshold is below a radius admitted by the cutoff. -/
theorem four_marked (β : ℝ) (hc : IsCutoff c)
    (x : Lattice N) {i j : Fin 4} (ij : i≠j)
    {g : SU2} (p : 0 < c g) {δ : ℝ} (m : δ < size g) :
    0 < expectation β c (fun U => (large x i j δ U : ℂ) • four y z t u U) := by
  let cut := opposite N
  let A := FlatMode.links (fineSite cut)
  let W := FlatMode.disturb A (fineSite x+unitStep i,j) g
  have q : 0 < wilsonWeight β c W := FlatMode.allowed (FlatMode.flat _) β hc _ p
  have r : δ < size (plaquette W (fineSite x) i j) := by
    unfold W A
    rwa [FlatMode.changed (FlatMode.flat _) x ij]
  have v : ContinuousAt (large x i j δ) W := by
    have h : Continuous fun U : GaugeField (N*2) => size (plaquette U (fineSite x) i j) :=
      ((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub continuous_const).norm
    apply (continuousAt_const (y:=(1:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_const.eventually_lt h.continuousAt r] with U hu
    exact if_pos (le_of_lt hu)
  have f : fermionLinks W=FlatMode.links cut :=
    (FlatMode.unchanged A x ij g).trans (FlatMode.lift cut)
  refine expectation_pos β hc (four y z t u W) (fun V h => four_nonneg a b cut V h W)
    (large x i j δ) (by intro U; unfold large; split <;> simp)
    (large_tame _ _ _ _ _) q v (by rw [large,if_pos r.le]; exact one_pos) ?_
  rw [f]
  exact (FlatMode.four cut cut W y z t u).2

end
end Paper.PairFlip

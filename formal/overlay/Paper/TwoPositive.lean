import Paper.TwoNearby

/-! # Strict positivity at nonzero lattice spacing

The integral is the massless expectation in the target, on the doubled
gauge grid. The test may be a coincidence of the two sites. -/

namespace Paper.PairFlip
open Matrix Filter Retained
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ} (x y : Lattice N)

theorem two_positive (β : ℝ) (hc : IsCutoff c) :
    0 < expectation β c (fun U =>
      latticeField x U (.bilinear true) * latticeField y U (.bilinear false)) := by
  let cut := opposite N
  let w := wilsonFamily N β hc
  obtain ⟨W,e,p⟩ := (positive_iff w _).mp (FlatMode.positive cut β hc)
  obtain ⟨U,_,u,_,b⟩ := simultaneous cut w p e (univ_mem (f:=𝓝 W))
  have t := witnessed _ (separate x y) β hc u (b x y).ne'
  simp only [positions,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,mul_one] at t
  exact t

lemma large_at (z : Lattice N) (i j : Fin 4) (δ : ℝ) {W : GaugeField (N*2)}
    (r : δ < size (plaquette W (fineSite z) i j)) :
    ContinuousAt (large z i j δ) W ∧ 0 < large z i j δ W := by
  have h : Continuous fun U : GaugeField (N*2) => size (plaquette U (fineSite z) i j) :=
    ((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub continuous_const).norm
  refine ⟨?_,by rw [large,if_pos r.le]; exact one_pos⟩
  apply (continuousAt_const (y:=(1:ℝ))).congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt h.continuousAt r] with U hu
  exact if_pos (le_of_lt hu)

theorem two_marked (β : ℝ) (hc : IsCutoff c)
    (z : Lattice N) {i j : Fin 4} (ij : i≠j)
    {g : SU2} (p : 0 < c g) {δ : ℝ} (m : δ < size g) :
    0 < expectation β c (fun U => (large z i j δ U : ℂ) •
      (latticeField x U (.bilinear true) * latticeField y U (.bilinear false))) := by
  let cut := opposite N
  let w := wilsonFamily N β hc
  let A := FlatMode.links (fineSite cut)
  let W := FlatMode.disturb A (fineSite z+unitStep i,j) g
  have q : 0 < w.density W := FlatMode.allowed (FlatMode.flat _) β hc _ p
  have r : δ < size (plaquette W (fineSite z) i j) := by
    unfold W A
    rwa [FlatMode.changed (FlatMode.flat _) z ij]
  have e : fermionLinks W=FlatMode.links cut :=
    (FlatMode.unchanged A z ij g).trans (FlatMode.lift cut)
  have h : Continuous fun U : GaugeField (N*2) => size (plaquette U (fineSite z) i j) :=
    ((continuous_subtype_val.comp (plaquette_continuous _ _ _)).sub continuous_const).norm
  obtain ⟨U,v,u,_,b⟩ := simultaneous cut w q e (S:={U | δ < size (plaquette U (fineSite z) i j)})
    (continuousAt_const.eventually_lt h.continuousAt r)
  have l := large_at z i j δ v
  let X := latticeField x U (.bilinear true) * latticeField y U (.bilinear false)
  have t := b x y
  have a := fun V r => weight cut V r _ (separate x y) U
  simp only [reading,positions,List.ofFn_succ,List.ofFn_zero,List.prod_cons,List.prod_nil,
    mul_one] at a t
  exact expectation_pos β hc X a (large z i j δ) (by intro T; unfold large; split <;> simp)
    (large_tame _ _ _ _ _) u l.1 l.2 (div_ne_zero_iff.mp t.ne').1

end
end Paper.PairFlip

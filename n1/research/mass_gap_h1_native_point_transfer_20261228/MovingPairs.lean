import D4Bridge.MovingInsertions

/-! Joint continuity on a separated set follows by applying the two-field polynomial estimate to the iterated filter. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}

variable {e : GapScale} {r : ℝ} {p q : Bool} {D E : ℝ → H →L[ℂ] H}
variable {α : Type} {L : Filter α} {X Y : α → Spatial} {x y : Spatial}
variable {w : ContDiffBump (0:ℝ)}

theorem variable_pair [L.NeBot] (d : FieldApprox Z e r p D) (f : FieldApprox Z e r q E)
    (hd : CoherentSlice J e D) (hf : CoherentSlice J e E)
    (hx : Tendsto X L (𝓝 x)) (hy : Tendsto Y L (𝓝 y))
    (sep : ∀ i, 6*(r+w.rOut) < ‖Y i-X i‖) (c : ℝ) :
    Tendsto (fun i => J.atPair e (X i) (Y i) D E c) L (𝓝 (J.atPair e x y D E c)) := by
  let m := max d.k f.k
  let K := max d.K f.K
  obtain ⟨u,B,h⟩ := pairCost_exists J m w ((d.growth 0).nonneg.trans (le_max_left _ f.K))
  let W (z : α × ℕ) : PolynomialPair J e m K w :=
    Z.spaced e (d.radius z.2) (f.radius z.2) (sep z.1)
      ((d.growth z.2).enlarge (le_max_left _ _) (le_max_left _ _))
      ((f.growth z.2).enlarge (le_max_right _ _) (le_max_right _ _))
  letI := curry_proper L
  apply (variable_limit
    (fun i n => (((d.A n).placed e (X i)).product ((f.A n).placed e (Y i))).corner e c)
    (fun i => J.atPair e (X i) (Y i) D E c) _
    (Eventually.of_forall fun i => d.pair_limit f (sep i) c)).mp
  exact h.corner_limit (D := J.atSite e x D) (F := J.atSite e y E)
    (l := L.curry atTop) W (variable_site d hd hx) (variable_site f hf hy) c

#print axioms XuGap.NativeSchwartz.variable_pair
end XuGap.NativeSchwartz

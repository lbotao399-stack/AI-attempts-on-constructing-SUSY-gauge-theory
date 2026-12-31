import ChargeLimit.MeanRead

/-! Finite support of the *theories* suffices. There is no need
for a finite index space, measurable singletons, a choice of positive
weights or measurability of the spaces of states themselves. -/
noncomputable section
open Paper MeasureTheory Filter Set Metric
namespace ChargeLimit.Ordered
variable {S : Type} [MeasurableSpace S] {P : Measure S} {T : S → QuantumTheory}

def FiniteSectors (P : Measure S) (T : S → QuantumTheory) : Prop :=
  ∃ U : Set QuantumTheory, U.Finite ∧ ∀ᵐ s ∂P, T s ∈ U

theorem FiniteSectors.of_finite [Finite S] (P : Measure S) (T : S → QuantumTheory) :
    FiniteSectors P T :=
  ⟨Set.range T,finite_range T,Eventually.of_forall fun s => mem_range_self s⟩

lemma FiniteSectors.bound (hf : FiniteSectors P T) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    {A : QuantumTheory → ℝ → Prop} (ha : ∀ R, IsWightman R → ∃ b, A R b)
    (hm : ∀ R b c, b ≤ c → A R b → A R c) :
    ∃ c : ℝ, ∀ᵐ s ∂P, A (T s) c := by
  obtain ⟨U,hU,hu⟩ := hf
  let V := U ∩ {R | IsWightman R}
  haveI : Finite V := (hU.inter_of_left _).to_subtype
  choose b hb using fun R : V => ha R.val R.property.2
  obtain ⟨c,hc⟩ := (finite_range b).bddAbove
  refine ⟨c,?_⟩
  filter_upwards [hu,hw] with s hs W
  let R : V := ⟨T s,hs,W⟩
  exact hm _ _ _ (hc (mem_range_self R)) (hb R)

variable [IsFiniteMeasure P]

theorem FiniteSectors.control (hf : FiniteSectors P T) (hw : ∀ᵐ s ∂P, IsWightman (T s))
    {k : ℕ} (u : Input k) : u.Control P T := by
  constructor
  · intro m z hz
    obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hz)
    have h (R : QuantumTheory) (W : IsWightman R) :
        ∃ b : ℝ, ∀ v ∈ closedBall z r,
          ‖deform (R.continued u.labels) (packet u.tests) (node m) u.radius v‖ ≤ b := by
      have hd := deform_diff (W.analytic u.labels) (packet_smooth u.tests).continuous
        (packet_compact u.compact) (node_pos m) u.size
      exact (isCompact_closedBall z r).exists_bound_of_continuousOn (hd.continuousOn.mono hs)
    obtain ⟨c,hc⟩ := hf.bound hw h (fun _ _ _ h₁ h₂ v hv => (h₂ v hv).trans h₁)
    exact ⟨r,fun _ => c,hr,hs,integrable_const _,hc⟩
  · have h (R : QuantumTheory) (W : IsWightman R) :
        ∃ b : ℝ, ∀ m, ‖u.shiftedIntegral R m‖ ≤ b := by
      obtain ⟨b,hb⟩ := (isBounded_range_of_tendsto _ (u.shifted_limit W)).exists_norm_le
      exact ⟨b,fun m => hb _ (mem_range_self m)⟩
    obtain ⟨c,hc⟩ := hf.bound hw h (fun _ _ _ h₁ h₂ m => (h₂ m).trans h₁)
    exact ⟨fun _ => c,integrable_const _,hc⟩

end ChargeLimit.Ordered

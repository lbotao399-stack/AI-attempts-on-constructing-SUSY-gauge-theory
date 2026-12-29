import D4Bridge.CornerContinuity

/-! A single countable dense set suffices for every integer energy bound with the same constants on the entire log-time half-line. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι}
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {F : PointMultiplet Z.fields.susy V τ} {C : MultipletChart Z F} {s l : V}

variable {α : Type} {G : SphereFlows α} {ρ : SphereLaw}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : AngleModes ρ G E} {O : WilsonTable E V} {ω : UnitSphere₃}
variable {t₀ : ℝ}

theorem countable_angles (t₀ : ℝ) : ∃ g : ℕ → EquatorTime t₀, DenseRange g := by
  let e : UnitSphere₃ := ⟨euclidAxis 1,by simp [euclidAxis,EuclideanSpace.norm_single]⟩
  have he : e.val 0 = 0 := by simp [e,euclidAxis,EuclideanSpace.single_apply]
  letI : Nonempty (EquatorTime t₀) := ⟨(⟨e,he⟩,⟨t₀,Set.left_mem_Ici⟩)⟩
  letI : SecondCountableTopology Momentum := by infer_instance
  letI : SecondCountableTopology UnitSphere₃ :=
    inferInstanceAs (SecondCountableTopology ↥{w : Momentum | ‖w‖ = 1})
  letI : SecondCountableTopology {ω : UnitSphere₃ // ω.val 0 = 0} :=
    inferInstanceAs (SecondCountableTopology ↥{ω : UnitSphere₃ | ω.val 0 = 0})
  exact TopologicalSpace.exists_dense_seq _

variable [FiniteDimensional ℂ E]

theorem continuous_ordered (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) (b : Bool) (a w : V) (m n : ℕ) :
    Continuous (fun p : EquatorTime t₀ =>
      J.dampedCut m (orderedCut C A O p.1.val b a w p.2.val) n) := by
  have hr : Continuous (fun p : EquatorTime t₀ => SiteData.rate b p.2.val) := by
    cases b
    · exact continuous_const
    have h : Continuous (fun x : EquatorTime t₀ => x.2.val) := continuous_subtype_val.comp continuous_snd
    exact Complex.continuous_ofReal.comp h.neg.rexp
  exact (J.lower m).continuous.comp (hr.smul
    ((pair_at_time C t₀ a w (1+n)).sub (forecast_at_time C A hc a w (1+n))))

def cornerEstimate (C : MultipletChart Z F) (A : AngleModes ρ G E)
    (O : WilsonTable E V) (b : Bool) (a w : V) (m : ℕ) (K δ : ℝ)
    (p : EquatorTime t₀) (n : ℕ) : Prop :=
  ‖J.dampedCut m (orderedCut C A O p.1.val b a w p.2.val) n‖ ≤
    K * Real.exp (-δ*p.2.val)

theorem extend_corner {g : ℕ → EquatorTime t₀} (hg : DenseRange g)
    (hc : ∀ j, ContinuousOn (O.c j) (Set.Ici t₀)) {b : Bool} {a w : V} {m : ℕ} {K δ : ℝ}
    (n : ℕ) (h : ∀ j, cornerEstimate C A O b a w m K δ (g j) n) (p : EquatorTime t₀) :
    cornerEstimate C A O b a w m K δ p n := by
  have ht : Continuous (fun x : EquatorTime t₀ => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  exact hg.induction_on p
    (isClosed_le (continuous_ordered C A hc b a w m n).norm
      (continuous_const.mul (continuous_const.mul ht).rexp)) h

#print axioms XuGap.NativeSchwartz.countable_angles
#print axioms XuGap.NativeSchwartz.continuous_ordered
#print axioms XuGap.NativeSchwartz.cornerEstimate
#print axioms XuGap.NativeSchwartz.extend_corner
end XuGap.NativeSchwartz

import ChargeLimit.OrbitMinimum

/-! The same projection can be obtained using translates which are
arbitrarily far away in a spacelike direction. We only need the fact
that a common late translate works for every finite list of offsets. -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : Rep H) {x : H} {S : Set H} {a : ℝ → X}

lemma hull_far (hs : Convex ℝ S)
    (ha : ∀ b, ∀ᶠ t in atTop, R.U (a t+b) x ∈ S) {v : H} (hv : v ∈ R.hull x) :
    ∀ᶠ t in atTop, R.U (a t) v ∈ S := by
  apply mem_convexHull_iff.mp hv {z | ∀ᶠ t in atTop, R.U (a t) z ∈ S}
  · rintro _ ⟨b,rfl⟩
    simp only [Set.mem_setOf_eq,← R.add]
    exact ha b
  intro w hw u hu c d hc hd he
  change ∀ᶠ t in atTop, R.U (a t) (c • w+d • u) ∈ S
  filter_upwards [hw,hu] with t ht ht'
  change (R.op (a t)).restrictScalars ℝ (c • w+d • u) ∈ S
  rw [map_add,map_smul,map_smul]
  exact hs ht ht' hc hd he

variable [CompleteSpace H]

theorem P_closure (hs : Convex ℝ S)
    (ha : ∀ b, ∀ᶠ t in atTop, R.U (a t+b) x ∈ S) : (R.P x:H) ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨v,hv,he⟩ := Metric.mem_closure_iff.mp (R.P_mem x) ε hε
  obtain ⟨t,ht⟩ := (R.hull_far hs ha hv).exists
  exact ⟨_,ht,by rwa [← R.fixed_mem (R.P x) (a t),(R.U (a t)).isometry.dist_eq]⟩

end ChargeLimit.Spectral.Rep

import StressSamples.Tolerance

/-! Choose one late period and then one late cutoff for every finite initial segment. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

abbrev orderedTail := (atTop : Filter ℕ).curry (atTop : Filter ℕ)

theorem tail_of_limits {f : ℕ → ℕ → ℂ} {b : ℕ → ℂ} {z : ℂ}
    (c : ∀ᶠ i in atTop, Tendsto (f i) atTop (𝓝 (b i))) (p : Tendsto b atTop (𝓝 z))
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ u in orderedTail, dist (f u.1 u.2) z < δ := by
  rw [orderedTail, eventually_curry_iff]
  filter_upwards [c,Metric.tendsto_nhds.mp p (δ/2) (half_pos hd)] with i hi hp
  filter_upwards [Metric.tendsto_nhds.mp hi (δ/2) (half_pos hd)] with N hN
  exact (dist_triangle (f i N) (b i) z).trans_lt (by linarith)

theorem step_exists {E : ℕ × ℕ → Prop} (h : ∀ᶠ u in orderedTail, E u)
    (bound : ℕ → ℕ) (last : ℕ × ℕ) :
    ∃ u : ℕ × ℕ, last.1 < u.1 ∧ last.2 < u.2 ∧ bound u.1 ≤ u.2 ∧ E u := by
  rw [orderedTail, eventually_curry_iff] at h
  obtain ⟨i,hi,hE⟩ := ((eventually_gt_atTop last.1).and h).exists
  obtain ⟨N,hN,hb,he⟩ :=
    ((eventually_gt_atTop last.2).and ((eventually_ge_atTop (bound i)).and hE)).exists
  exact ⟨⟨i,N⟩,hi,hN,hb,he⟩

theorem increasing (E : ℕ → ℕ × ℕ → Prop)
    (h : ∀ m, ∀ᶠ u in orderedTail, E m u) (bound : ℕ → ℕ → ℕ) :
    ∃ i N : ℕ → ℕ, StrictMono i ∧ StrictMono N ∧
      ∀ m, bound m (i m) ≤ N m ∧ E m (i m,N m) := by
  choose step hs using fun m last => step_exists (h m) (bound m) last
  let z : ℕ → ℕ × ℕ := Nat.rec (step 0 (0,0)) (fun m w => step (m+1) w)
  refine ⟨fun m => (z m).1,fun m => (z m).2,
    strictMono_nat_of_lt_succ (fun m => (hs _ (z m)).1),
    strictMono_nat_of_lt_succ (fun m => (hs _ (z m)).2.1),?_⟩
  rintro (_|m)
  · exact (hs 0 (0,0)).2.2
  · exact (hs (m+1) (z m)).2.2

theorem together {J : Type*} (e : J ↪ ℕ) (f : J → ℕ → ℕ → ℕ → ℂ)
    (b : J → ℕ → ℕ → ℂ) (z : J → ℕ → ℂ)
    (c : ∀ j m, ∀ᶠ i in atTop, Tendsto (f j m i) atTop (𝓝 (b j m i)))
    (p : ∀ j m, Tendsto (b j m) atTop (𝓝 (z j m)))
    (δ : J → ℕ → ℝ) (hd : ∀ j m, 0 < δ j m)
    (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) :
    ∃ i N : ℕ → ℕ, StrictMono i ∧ StrictMono N ∧
      ∀ m, A m ≤ i m ∧ B m (i m) ≤ N m ∧ ∀ j, e j ≤ m →
        dist (f j m (i m) (N m)) (z j m) < δ j m := by
  let E (m : ℕ) (u : ℕ × ℕ) := A m ≤ u.1 ∧ ∀ j, e j ≤ m →
    dist (f j m u.1 u.2) (z j m) < δ j m
  have h : ∀ m, ∀ᶠ u in orderedTail, E m u := by
    intro m
    have hi : ∀ᶠ u in orderedTail, A m ≤ u.1 := by
      rw [orderedTail,eventually_curry_iff]
      exact (eventually_ge_atTop (A m)).mono fun i h => Eventually.of_forall fun _ => h
    have fin : (e ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage e.injective.injOn
    exact hi.and ((eventually_all_finite fin).mpr fun j _ =>
      tail_of_limits (c j m) (p j m) (hd j m))
  obtain ⟨i,N,hi,hN,r⟩ := increasing E h B
  exact ⟨i,N,hi,hN,fun m => ⟨(r m).2.1,(r m).1,(r m).2.2⟩⟩

#print axioms StressSamples.orderedTail
#print axioms StressSamples.tail_of_limits
#print axioms StressSamples.step_exists
#print axioms StressSamples.increasing
#print axioms StressSamples.together

end StressSamples

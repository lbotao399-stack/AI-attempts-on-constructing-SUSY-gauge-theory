import CommonRing.MovingImage

/-! The cutoff filter may depend on the period. Only the final family of tests has to separate. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000

variable {P N : Type*} {l : Filter P} {k : P → Filter N}

theorem ordered_limit {X : Type*} [TopologicalSpace X] {a : P → N → X}
    {b : P → X} {c : X} (inner : ∀ᶠ p in l, Tendsto (a p) (k p) (𝓝 (b p)))
    (outer : Tendsto b l (𝓝 c)) :
    Tendsto (fun z : P × N => a z.1 z.2)
      (l.bind fun p => (k p).map (Prod.mk p)) (𝓝 c) := by
  intro s hs
  obtain ⟨u,hu,ho,hc⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ p in l, ∀ᶠ n in k p, a p n ∈ s
  filter_upwards [inner,outer.eventually (ho.eventually_mem hc)] with p hp hbp
  exact hp.eventually ((ho.eventually_mem hbp).mono (fun _ h => hu h))

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F]

theorem ordered_detectors (q : E →ₗ[ℂ] F)
    (L : I → P → N → F →ₗ[ℂ] ℂ) (B : I → P → F →ₗ[ℂ] ℂ)
    (A : I → F →ₗ[ℂ] ℂ)
    (inner : ∀ i x, ∀ᶠ p in l, Tendsto (fun n => L i p n x) (k p) (𝓝 (B i p x)))
    (outer : ∀ i x, Tendsto (fun p => B i p x) l (𝓝 (A i x)))
    (detect : ∀ x, (∀ i, A i x = 0) → x = 0)
    (x : P → N → E) (b : I → P → ℂ)
    (small : ∀ i, ∀ᶠ p in l, Tendsto (fun n => L i p n (q (x p n))) (k p) (𝓝 (b i p)))
    (vanish : ∀ i, Tendsto (b i) l (𝓝 0)) (f : F →ₗ[ℂ] ℂ) :
    Tendsto (fun z : P × N => f (q (x z.1 z.2)))
      (l.bind fun p => (k p).map (Prod.mk p)) (𝓝 0) :=
  moving_image (D := P × N) q (fun i z => L i z.1 z.2) A
    (fun i y => ordered_limit (a := fun p n => L i p n y) (inner i y) (outer i y)) detect
    (fun z => x z.1 z.2) (fun i => ordered_limit
      (a := fun p n => L i p n (q (x p n))) (small i) (vanish i)) f

#print axioms XuGap.NativeSchwartz.ordered_limit
#print axioms XuGap.NativeSchwartz.ordered_detectors
end XuGap.NativeSchwartz

import WardInterpolation.Finite

/-! Passage from the limiting, centred estimate of Schedule symmetry (16)
to the finite tests. Convergence of each inserted label is enough here.
The preceding raw-array criterion does not require these limits. -/

noncomputable section
open Filter
open scoped Topology
namespace WardInterpolation

/-- A limit at fixed outer index is needed only eventually. No exchange
of the two limits and no common threshold in the inner index. -/
theorem of_iterated {f : Raw} {box : ℕ → ℂ} {z : ℂ}
    (inner : ∀ᶠ i in atTop, Tendsto (fun N => f (i,N)) atTop (𝓝 (box i)))
    (outer : Tendsto box atTop (𝓝 z)) : Tendsto f tailFilter (𝓝 z) := by
  intro s hs
  obtain ⟨t, hts, ht, hz⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ d in tailFilter, f d ∈ s
  rw [tailFilter, eventually_curry_iff]
  filter_upwards [inner, outer.eventually (ht.mem_nhds hz)] with i hi hit
  exact (hi.eventually (ht.mem_nhds hit)).mono fun _ h => hts h

variable {L I : Type*} [AddCommGroup L] [Module ℂ L]
  {A : Observations L I} {J : Current L I} {D : Submodule ℂ L} {x : L}

/-- Separate limits indexed by the probes. In particular two selections
need not have the same limiting functional. -/
structure Limits (A : Observations L I) (J : Current L I) (D : Submodule ℂ L) (x : L) where
  vacuum : I → ℂ
  flux : I → ℂ
  word : I → ℂ
  insert : I → L → ℂ
  hv : ∀ p, Tendsto (J.anchor p x) tailFilter (𝓝 (vacuum p))
  hf : ∀ p, Tendsto (J.flux p x) tailFilter (𝓝 (flux p))
  hw : ∀ p, Tendsto (A.word p) tailFilter (𝓝 (word p))
  hi : ∀ p, ∀ y ∈ D, Tendsto (A.insert p y) tailFilter (𝓝 (insert p y))

variable (Z : Limits A J D x)

def Limits.error (p : I) (y : L) : ℂ := Z.flux p - (Z.insert p y + Z.vacuum p * Z.word p)

theorem Limits.residual {y : L} (hy : y ∈ D) (p : I) :
    Tendsto (fun d => J.flux p x d - (A.insert p y d + Z.vacuum p * A.word p d))
      tailFilter (𝓝 (Z.error p y)) :=
  (Z.hf p).sub ((Z.hi p y hy).add (tendsto_const_nhds.mul (Z.hw p)))

theorem Limits.raw {S : Finset I}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ y ∈ D, ∀ p ∈ S, ‖Z.error p y‖ < ε) :
    TestOn A J D x S := by
  intro ε hε
  obtain ⟨y, hy, h⟩ := approx ε hε
  refine ⟨y, hy, fun p hp => ⟨Z.vacuum p, ?_⟩⟩
  have first := Metric.tendsto_nhds.mp (Z.hv p) ε hε
  simp only [dist_eq_norm] at first
  exact first.and ((Z.residual hy p).norm.eventually (gt_mem_nhds (h p hp)))

/-- A common approximant is required only on each small block, at
each tolerance separately. The answer is exact on all probes. -/
theorem Limits.finite_limit_iff [FiniteDimensional ℂ D] :
    (∀ S : Finset I, S.card ≤ budget A D → ∀ ε : ℝ, 0 < ε →
      ∃ y ∈ D, ∀ p ∈ S, ‖Z.error p y‖ < ε) ↔
    ∃ y ∈ D, ∀ p, Z.flux p = Z.insert p y + Z.vacuum p * Z.word p := by
  constructor
  · intro h
    obtain ⟨y, hy, eq⟩ := (finite_iff A J (D := D) x).mp (fun S hs => Z.raw (h S hs))
    refine ⟨y, hy, fun p => ?_⟩
    have hc : readArray (J.anchor p x) = constants (Z.vacuum p) := by
      apply germ_eq.mpr
      simpa only [sub_self] using (Z.hv p).sub (tendsto_const_nhds (x := Z.vacuum p))
    have matchp := matches_of_read A J (congrFun eq p)
    rw [hc, scalar_constant] at matchp
    exact sub_eq_zero.mp (tendsto_nhds_unique (Z.residual hy p) matchp.2)
  · rintro ⟨y, hy, eq⟩ S _ ε hε
    refine ⟨y, hy, fun p _ => ?_⟩
    simpa only [Limits.error, eq, sub_self, norm_zero] using hε

end WardInterpolation
end

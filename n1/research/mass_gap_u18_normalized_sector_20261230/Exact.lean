import PhysicalSector.Mass

/-! One common choice of periods and cutoffs for both signs, and one
full-measure event for all claims about the physical component. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open scoped InnerProductSpace Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    {s : Selection P.R} {d : Decomposition (P.limit s).T}
    {G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ}
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ}

structure Interacting (E : FieldNodes.Euclid P) (s : Selection P.R)
    (d : Decomposition (P.limit s).T)
    (G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) (l : d.Λ) : Prop where
  physical : Physical s d S ξ l
  realized : Realized (family P s d G) (E.o s).star l
  stationary_null : stationary (P.limit s) (d.F l) = LinearMap.ker (P.limit s).read
  injective : FieldInjective (d.F l).theory
  running : LogRunning (d.F l).theory
  nonfree : Nonfree (d.F l).theory

/-- The marked test is fixed. The four-field test may vary with j.
Every lattice on the diagonal gives both signs, and the diagonal
does not depend on the sector. -/
def Observed (E : FieldNodes.Euclid P) (X : Auxiliary P) (s : Selection P.R)
    (d : Decomposition (P.limit s).T)
    (G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) : Prop :=
  ∃ (p r : ℕ → ℕ) (V : ℕ → Fin 4 → Label) (f : ℕ → Fin 4 → Test)
      (u : ℕ → Fin 7 → E4) (A : Label) (z : ℂ) (c : ℝ),
    let B := fun j => X.pair (s.p (p j)) (s.c (r j)) X.f X.g
    let a := z^2 * ξ * (∫ x, X.f x) * (∫ x, X.g x)
    let M := fun j => measured P.R (s.p (p j)) (s.c (r j)) (V j) (f j) (u j)
    let M₀ := fun j => measured (Ordered.atZero X.R0) (s.p (p j)) (s.c (r j)) (V j) (f j) (u j)
    StrictMono (s.p ∘ p) ∧ StrictMono (s.c ∘ r) ∧
    LatticeDag.Xi.PlusExact X A ∧ z ≠ 0 ∧ (P.limit s).read A = z • (P.limit s).T.φ ∧
    0 < c ∧ c ≤ a.re ∧ (∀ j, c ≤ (B j).re) ∧ Tendsto B atTop (𝓝 a) ∧
    (∀ j i, V j i ∈ Label.dim 6) ∧ (∀ j, Later (f j)) ∧ (∀ j i, u j i 0 = 0) ∧
    (∀ j, (M j).re < signedValue.re / 2 ∧ (M₀ j).re < signedValue.re / 2) ∧
    signedValue.re < 0 ∧ (Tendsto M atTop (𝓝 signedValue) ∧ Tendsto M₀ atTop (𝓝 signedValue)) ∧
    ∀ᵐ l ∂d.μ, Interacting E s d G S ξ l ∧
      (let T := (d.F l).theory
       let W := (P.limit s).read A
       ⟪(T.Ω : T.H), (T.field W X.f (T.field W X.g T.Ω) : T.H)⟫_ℂ = a) ∧
      Tendsto (fun j => component (family P s d G) l (V j) (f j) (u j)) atTop (𝓝 signedValue)

structure Conclusion (E : FieldNodes.Euclid P) (X : Auxiliary P) (s : Selection P.R)
    (d : Decomposition (P.limit s).T)
    (G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) : Prop extends Result E X s d G S ξ where
  zero_lattice : IsLatticeLimit ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) (family P s d G)
  zero_limit : LimitIs ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) s.S
  zero_typical : Typical ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) (family P s d G)
  equal_rank : ∀ k, Module.finrank ℂ ↥(LinearMap.ker (P.limit s).read ⊓ Label.dim k) =
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim k)
  signed : Signed (family P s d G) s.S
  typical : Typical (P.R.sub s.p s.c s.hp s.hc) (family P s d G)
  observed : Observed E X s d G S ξ
  interacting : ∀ᵐ l ∂d.μ, Interacting E s d G S ξ l

set_option maxHeartbeats 800000 in
theorem conclusion (h : Inputs P E D X n o) (rk : MixedTests P E) (r : Result E X s d G S ξ)
    (four : MixedCluster s.S (E.o s).star) (two : MixedRunning (E.G s) (E.o s).star) :
    Conclusion E X s d G S ξ := by
  haveI := d.prob
  obtain ⟨eq, faithful⟩ := sector_rank h rk s r.operators d r.decomposition
  obtain ⟨sg, ty, full⟩ := nonfree h r four two
  have all : ∀ᵐ l ∂d.μ, Interacting E s d G S ξ l := by
    filter_upwards [full, faithful] with l ⟨a, b, m, k⟩ ⟨t, _, inj⟩
    exact ⟨a, b, t, inj, m, k⟩
  have ze : Ordered.atZero X.R0 = D.R := Ordered.atZero_eq h.renorm.atZero
  have zl : LimitIs ((Ordered.atZero X.R0).sub s.p s.c s.hp s.hc) s.S := by
    rw [ze]
    exact massless_limit h s
  refine ⟨r, ?_, zl, ?_, eq, sg, ty, ?_, all⟩
  · rw [ze]; exact massless_lattice h s r.lattice
  · rw [ze]; exact massless_typical h s r.lattice sg
  obtain ⟨q, e, A, z, c, hq, he, ha, hz, hc, read, low, vals⟩ := r.agrees
  obtain ⟨l, hl⟩ := r.full.exists
  obtain ⟨val, bound, tiny⟩ := vals l hl
  rw [val] at bound tiny
  obtain ⟨p, b, V, f, u, mp, mb, pos, lim, hv, hf, hu, neg, neg₀, sectors⟩ :=
    simultaneous_tests (B := fun i N => X.pair (s.p i) (s.c N) X.f X.g)
      s.limit zl sg hq he tiny low
  have late := (Complex.continuous_re.continuousAt.tendsto.comp neg).eventually
    (gt_mem_nhds (show signedValue.re < signedValue.re / 2 by linarith [signed_negative]))
  have late₀ := (Complex.continuous_re.continuousAt.tendsto.comp neg₀).eventually
    (gt_mem_nhds (show signedValue.re < signedValue.re / 2 by linarith [signed_negative]))
  obtain ⟨j, mj, hj⟩ := extraction_of_frequently_atTop (late.and late₀).frequently
  refine ⟨p ∘ j, b ∘ j, V ∘ j, f ∘ j, u ∘ j, A, z, c, s.hp.comp (mp.comp mj),
    s.hc.comp (mb.comp mj), ha, hz, read, hc, bound, fun i => pos (j i),
    lim.comp mj.tendsto_atTop, fun i => hv (j i), fun i => hf (j i), fun i => hu (j i),
    hj, signed_negative, ⟨neg.comp mj.tendsto_atTop, neg₀.comp mj.tendsto_atTop⟩, ?_⟩
  filter_upwards [all, sectors] with l a t
  exact ⟨a, (vals l a.physical).1, t.comp mj.tendsto_atTop⟩

theorem Conclusion.sector (r : Conclusion E X s d G S ξ) :
    ∃ l, Interacting E s d G S ξ l ∧
      ∃ (V : ℕ → Fin 4 → Label) (f : ℕ → Fin 4 → Test) (u : ℕ → Fin 7 → E4),
        (∀ j i, V j i ∈ Label.dim 6) ∧ (∀ j, Later (f j)) ∧ (∀ j i, u j i 0 = 0) ∧
        Tendsto (fun j => component (family P s d G) l (V j) (f j) (u j)) atTop (𝓝 signedValue) := by
  haveI := d.prob
  obtain ⟨_, _, V, f, u, _, _, _, _, _, _, _, _, _, _, _, _, hV, hf, hu, _, _, _, full⟩ := r.observed
  obtain ⟨l, a, _, t⟩ := full.exists
  exact ⟨l, a, V, f, u, hV, hf, hu, t⟩

theorem Conclusion.targets (r : Conclusion E X s d G S ξ) :
    Existence ∧ FinalNonfree ∧ FinalMassless :=
  ⟨⟨_, _, family P s d G, r.lattice, r.full.mono fun _ a => ⟨a.sym, a.good.no_number⟩⟩,
   ⟨_, _, family P s d G, r.lattice, r.interacting.mono fun _ a => ⟨a.physical.good, a.nonfree⟩⟩,
   ⟨_, (Ordered.atZero X.R0).sub s.p s.c s.hp s.hc, family P s d G, fun _ _ => rfl,
     r.zero_lattice, r.full.mono fun _ a => a.good⟩⟩

theorem exact_sector (h : Inputs P E D X n o) (rk : MixedTests P E) (w : PairWindows X)
    (tests : ∀ s : Selection P.R, PairAt X s →
      MixedCluster s.S (E.o s).star ∧ MixedRunning (E.G s) (E.o s).star) :
    ∃ s d G S ξ, Conclusion E X s d G S ξ := by
  obtain ⟨s, a⟩ := selection h w
  obtain ⟨d, G, S, ξ, r⟩ := application h s a
  exact ⟨s, d, G, S, ξ, conclusion h rk r (tests s a).1 (tests s a).2⟩

#print axioms PhysicalSector.Interacting
#print axioms PhysicalSector.Observed
#print axioms PhysicalSector.Conclusion
#print axioms PhysicalSector.conclusion
#print axioms PhysicalSector.Conclusion.sector
#print axioms PhysicalSector.Conclusion.targets
#print axioms PhysicalSector.exact_sector
end PhysicalSector

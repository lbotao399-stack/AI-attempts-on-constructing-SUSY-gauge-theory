import PhysicalSector.Family
import PhysicalSector.Threshold

/-! All properties are attached to a single decomposition. The common
coefficient is fixed by the periodic measurement before choosing a sector. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open scoped InnerProductSpace Topology
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}

theorem scaled {T : Theory} {ξ w z : ℂ} (r : Reading T ξ w) (V : T.L)
    (e : V = z • T.φ) (f g : Test) :
    ⟪(T.Ω : T.H), (T.field V f (T.field V g T.Ω) : T.H)⟫_ℂ =
      z^2 * ξ * (∫ x, f x) * ∫ x, g x := by
  rw [e]
  simp only [map_smul, LinearMap.smul_apply,
    Submodule.coe_smul, inner_smul_right, r.pair]
  ring

/-- One component of the actual disintegration. The same expansion
coefficients and the same labels are used in every component. -/
structure Physical (s : Selection P.R) (d : Decomposition (P.limit s).T)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) (l : d.Λ) : Prop where
  sym : SYM (d.F l).theory
  good : Good (d.F l).theory
  pure : SectorPurity.Extreme (d.F l).theory
  expansion : ∃ S' : (d.F l).theory.ShortDistance 6 6,
    S'.c = S.c ∧ S'.D = S.D ∧ RingAt (d.F l).theory S' ξ
  chart : ∃ w, Reading (d.F l).theory ξ w ∧
    ∃ M : Ward.Model (d.F l).theory, Matched M ξ w ∧
      XuGap.PhysicalCircles M.C (M.C.mean M.s) ∧
      Measurements M.Z (XuGap.NativeSchwartz.stressLabel M.C (2 * M.c)) ∧
      Gap (d.F l).theory M

/-- The measured twisted insertion converges to the expectation of the
two corresponding fields in every physical component. -/
def Agreement (X : Auxiliary P) (s : Selection P.R) (d : Decomposition (P.limit s).T)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) : Prop :=
  ∃ (q e : ℕ → ℕ) (V : Label) (z : ℂ) (c : ℝ),
    StrictMono q ∧ StrictMono e ∧ LatticeDag.Xi.PlusExact X V ∧ z ≠ 0 ∧ 0 < c ∧
    (P.limit s).read V = z • (P.limit s).T.φ ∧
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (X.pair (s.p i) (s.c N) X.f X.g).re) ∧
    ∀ l, Physical s d S ξ l →
      let T := (d.F l).theory
      let A := (P.limit s).read V
      let value := ⟪(T.Ω : T.H), (T.field A X.f (T.field A X.g T.Ω) : T.H)⟫_ℂ
      value = z^2 * ξ * (∫ x, X.f x) * (∫ x, X.g x) ∧ c ≤ value.re ∧
      LatticeDag.Xi.Tiny fun i N => X.pair (s.p (q i)) (s.c (e N)) X.f X.g - value

theorem agreement (s : Selection P.R) (d : Decomposition (P.limit s).T)
    (S : (P.limit s).T.ShortDistance 6 6) {ξ : ℂ} (pair : PositivePair X s ξ) :
    Agreement X s d S ξ := by
  obtain ⟨q, e, z, V, c, mq, me, nz, eq, a, pos, low, h, lim⟩ := pair
  refine ⟨q, e, V, z, c, mq, me, a, nz, pos, eq, low, fun l hl => ?_⟩
  obtain ⟨w, r, _⟩ := hl.chart
  have val := scaled (z := z) r ((P.limit s).read V) eq X.f X.g
  exact ⟨val, val.symm ▸ h, val.symm ▸ lim⟩

structure Result (E : FieldNodes.Euclid P) (X : Auxiliary P) (s : Selection P.R)
    (d : Decomposition (P.limit s).T)
    (G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ)
    (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ) : Prop where
  zero : EnergyZero (P.limit s).T
  operators : Operators (P.limit s).T
  decomposition : Decomposes d
  ring : RingAt (P.limit s).T S ξ
  nonzero : ξ ≠ 0
  agrees : Agreement X s d S ξ
  lattice : IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) (family P s d G)
  star : ∀ᵐ l ∂d.μ, ∀ V,
    (d.F l).theory.star ((P.limit s).read V) = (P.limit s).read ((E.o s).star V)
  full : ∀ᵐ l ∂d.μ, Physical s d S ξ l

set_option maxHeartbeats 800000 in
theorem application_at (h : Inputs P E D X n o) (s : Selection P.R) (a : PairAt X s)
    (d : Decomposition (P.limit s).T) (hd : Decomposes d) :
    ∃ G S ξ, Result E X s d G S ξ := by
  obtain ⟨energy, null, fields, exp, ring, per, sy, clauses⟩ := physical_nodes h
  obtain ⟨hl, ho⟩ := clauses s (energy s)
  have tie := (Recon.latticeNodes P E (lattice_facts h) h.chosen).1
  obtain ⟨S, ξ, r⟩ := ring s (energy s)
  have pair := positive_pair s (energy s) hl ho tie a per Shell.auxiliaryTransfer
    (LatticeDag.Xi.plus_of_name h.named h.name h.renorm.plus) sy r
  have ne := pair_ne pair
  obtain ⟨G, lim⟩ := limit h s hl ho null d hd
  have b := Recon.builtLattice P E (lattice_facts h) h.chosen s
  refine ⟨G, S, ξ, energy s, ho, hd, r, ne, agreement s d S pair, lim,
    Eventually.of_forall fun _ => b.star, ?_⟩
  filter_upwards [sectors s (energy s) hl ho exp fields d hd r ne] with l ⟨a, num, ext, w, hw⟩
  obtain ⟨M⟩ := GoT.Physical.model_exists a
  have link := matched a M hw.nonzero hw.square hw.value
  obtain ⟨circ, measured, _⟩ := from_measurements a link
  exact ⟨a, ⟨LatticeGap.SYM.wightman a, num, a.a_pos, { a with }, gapOfTheory _ a⟩,
    extreme a, ext, w, hw, M, link, circ, measured, gap a M link⟩

theorem application (h : Inputs P E D X n o) (s : Selection P.R) (a : PairAt X s) :
    ∃ d G S ξ, Result E X s d G S ξ := by
  obtain ⟨energy, _, _, _, _, _, _, clauses⟩ := physical_nodes h
  obtain ⟨hl, ho⟩ := clauses s (energy s)
  obtain ⟨d, hd⟩ := split _ hl.spaces hl.rotations hl.charges ho
  exact ⟨d, application_at h s a d hd⟩

theorem final (h : Inputs P E D X n o) (w : PairWindows X) : Final := by
  obtain ⟨s, a⟩ := selection h w
  obtain ⟨d, G, S, ξ, t⟩ := application h s a
  exact ⟨_, _, family P s d G, t.lattice, t.full.mono fun _ a => a.good⟩

theorem massless (h : Inputs P E D X n o) (w : PairWindows X) (m : P.tr.Massless) : FinalMassless := by
  obtain ⟨s, a⟩ := selection h w
  obtain ⟨d, G, S, ξ, t⟩ := application h s a
  exact ⟨_, P.R.sub s.p s.c s.hp s.hc, family P s d G, fun _ _ => m _ _,
    t.lattice, t.full.mono fun _ a => a.good⟩

#print axioms PhysicalSector.scaled
#print axioms PhysicalSector.Physical
#print axioms PhysicalSector.Agreement
#print axioms PhysicalSector.agreement
#print axioms PhysicalSector.Result
#print axioms PhysicalSector.application_at
#print axioms PhysicalSector.application
#print axioms PhysicalSector.final
#print axioms PhysicalSector.massless
end PhysicalSector

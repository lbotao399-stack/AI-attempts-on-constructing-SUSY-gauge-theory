import PhysicalSector.Application
import PhysicalSector.Typical
import PhysicalSector.Running
import PhysicalSector.Moments
import PhysicalSector.PointMoment

/-! Interaction in the same decomposition and the same measured theory.
The inputs to the short-distance tests refer to the mixture only. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap LatticeDag
open LatticeGap.Xi (Auxiliary)
open scoped InnerProductSpace Topology ENNReal
namespace PhysicalSector

variable {P : Programme} {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : Auxiliary P} {n : FieldNodes.Names} {o : Ordered.Fields P}
    {s : Selection P.R} {d : Decomposition (P.limit s).T}
    {G : d.Λ → ∀ k : ℕ, (Fin k → (P.limit s).T.L) → (Fin k → Fin 4 → ℂ) → ℂ}
    {S : (P.limit s).T.ShortDistance 6 6} {ξ : ℂ}

theorem reflection_estimate (r : Result E X s d G S ξ) :
    FourEstimate (family P s d G) s.S (E.o s).star := by
  intro V f hf c
  exact second_moment s.limit r.lattice r.decomposition.operators r.star V hf c

theorem pair_estimate (h : Inputs P E D X n o) (r : Result E X s d G S ξ) :
    PairEstimate (family P s d G) (E.G s) (E.o s).star := by
  intro B x y lt z c t
  have b := Recon.builtLattice P E (lattice_facts h) h.chosen s
  exact sharp_variance (G := (family P s d G).W) b r.operators r.decomposition
    r.lattice.continues B (positions_ordered lt) (apart_ordered lt t) (apart_eq x y t) z c

theorem cumulant_sectors (h : Inputs P E D X n o) (price : ∀ s, PairAt X s)
    (c : ∀ s : Selection P.R, MixedCluster s.S (E.o s).star) : P.CumulantSectors := by
  intro s _ d hd
  obtain ⟨G, S, ξ, r⟩ := application_at h s (price s) d hd
  exact cumulant r.lattice (r.full.mono fun _ a => a.good.wightman)
    (signed (reflection_estimate r) (c s))

theorem running_sectors (h : Inputs P E D X n o) (price : ∀ s, PairAt X s)
    (m : ∀ s : Selection P.R, MixedRunning (E.G s) (E.o s).star) : P.RunningSectors := by
  intro s _ d hd
  obtain ⟨G, S, ξ, r⟩ := application_at h s (price s) d hd
  exact running r.lattice (r.full.mono fun _ a => a.good.wightman) (pair_estimate h r) (m s)

/-- All simultaneous properties that will be retained upon selecting one
component. No uncountable intersection of pointwise energy bounds. -/
structure Realized (v : Vacua) (σ : Label → Label) (l : v.Λ) : Prop where
  continues : ∀ k (V : Fin k → Label), Continues (v.T l) (fun j => v.read l (V j)) (v.W l k V)
  onto : Function.Surjective (v.read l)
  dim : ∀ n, (v.T l).dim n = (Label.dim n).map (v.read l)
  star : ∀ V, (v.T l).star (v.read l V) = v.read l (σ V)
  null : ∀ n, Module.finrank ℂ ↥(LinearMap.ker (v.read l) ⊓ Label.dim n) ≤
    Module.finrank ℂ ↥(freeNull ⊓ Label.dim n)

theorem realized (r : Result E X s d G S ξ) :
    ∀ᵐ l ∂d.μ, Physical s d S ξ l ∧ Realized (family P s d G) (E.o s).star l := by
  have hv := r.lattice
  filter_upwards [r.full, hv.continues, hv.onto, hv.dim, r.star, hv.null] with l p c o m a u
  exact ⟨p, c, o, m, a, u⟩

/-- The weaker four-field test alone suffices for a non-Gaussian
component with a quantitative witness. -/
def Detected {tr : Trajectory} (R : Renormalization tr) (v : Vacua) (l : v.Λ) : Prop :=
  ¬ GaussFour (v.T l) ∧
  ∃ (V : Fin 4 → Label) (f : Fin 4 → Test) (u : Fin 7 → E4) (c : ℝ),
    (∀ j, V j ∈ Label.dim 6) ∧ TimeOrdered f ∧ (∀ i, u i 0 = 0) ∧ 0 < c ∧
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ ‖measured R i N V f u‖) ∧ c/2 < ‖component v l V f u‖

theorem detect (h : Inputs P E D X n o) (r : Result E X s d G S ξ) (test : MixedWick s.S) :
    ∃ l, Physical s d S ξ l ∧ Realized (family P s d G) (E.o s).star l ∧
      Detected (P.R.sub s.p s.c s.hp s.hc) (family P s d G) l ∧
      (MixedRunning (E.G s) (E.o s).star → Nonfree (d.F l).theory) := by
  let v := family P s d G
  have hw : ∀ᵐ l ∂v.μ, Wightman (v.T l) := r.full.mono fun _ a => a.good.wightman
  have extra : ∀ᵐ l ∂v.μ, MixedRunning (E.G s) (E.o s).star → LogRunning (v.T l) := by
    by_cases m : MixedRunning (E.G s) (E.o s).star
    · exact (running r.lattice hw (pair_estimate h r) m).mono fun _ a _ => a
    · exact Eventually.of_forall fun _ e => (m e).elim
  obtain ⟨V, f, u, c, hv, hf, hu, hc, law⟩ := finite_floor s.limit test
  obtain ⟨l, ⟨⟨p, b⟩, run⟩, big, ng⟩ := select r.lattice hw
    ((realized r).and extra) hv hf hu hc law
  exact ⟨l, p, b, ⟨ng, V, f, u, c, hv, hf, hu, hc, law, big⟩,
    fun m => ⟨ng, (run m).not_majoranaPair, (run m).not_canonical⟩⟩

theorem nonfree (h : Inputs P E D X n o) (r : Result E X s d G S ξ)
    (four : MixedCluster s.S (E.o s).star) (two : MixedRunning (E.G s) (E.o s).star) :
    Signed (family P s d G) s.S ∧ Typical (P.R.sub s.p s.c s.hp s.hc) (family P s d G) ∧
    ∀ᵐ l ∂d.μ, Physical s d S ξ l ∧ Realized (family P s d G) (E.o s).star l ∧
      LogRunning (d.F l).theory ∧ Nonfree (d.F l).theory := by
  have hw : ∀ᵐ l ∂d.μ, Wightman (d.F l).theory := r.full.mono fun _ a => a.good.wightman
  have sq := signed (reflection_estimate r) four
  have run := running r.lattice hw (pair_estimate h r) two
  have four' := cumulant r.lattice hw sq
  refine ⟨sq, typical s.limit r.lattice sq, ?_⟩
  filter_upwards [realized r, run, four'] with l ⟨p, b⟩ m ng
  exact ⟨p, b, m, ng, m.not_majoranaPair, m.not_canonical⟩

#print axioms PhysicalSector.reflection_estimate
#print axioms PhysicalSector.pair_estimate
#print axioms PhysicalSector.cumulant_sectors
#print axioms PhysicalSector.running_sectors
#print axioms PhysicalSector.Realized
#print axioms PhysicalSector.realized
#print axioms PhysicalSector.Detected
#print axioms PhysicalSector.detect
#print axioms PhysicalSector.nonfree
end PhysicalSector

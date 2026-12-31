import SectorGap.WordDescent
import LatticeDag.Split.Fields.Assemble

/-!
# An equivalent test for the two transfer conditions

Only the original lattice facts and short-distance frame are used.
The two descriptions agree under the numerical extraction hypothesis.
No uniqueness of the small-torus limit is needed.
-/

noncomputable section
namespace SectorGap.Handoff
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel LatticeDag.Split

variable {P : Programme} {E : Euclid P} {X : Auxiliary P}

def Tables (X : Auxiliary P) (s : Selection P.R) (t : ∀ n, Table n) : Prop :=
  (∀ n, Calibrated X s (t n)) ∧ ∀ n p, Meets (readings X s (t n) (t (n+2)) p)

section

variable (l : LatticeFacts P E) (cl : ClosedLeaves) (ch : Chosen P E)
  (words : SeparatedWords P E) (mass : MassZero X)
  (fr : ShortDistanceFrame freeM P) (energy : P.VacuumEnergyZero)
  (leaves : PeriodicLimits X)

include l cl ch words mass fr energy leaves

theorem universal_joint (h : Universal X) : Joint X := by
  intro s
  obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
  choose t ht using H.calibrate
  exact ⟨t,ht,fun n => h s n _ _ (ht n) (ht (n+2))⟩

theorem of_joint (h : Joint X) : NullInP X ∧ PeriodicDerivative X E := by
  have both (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q) (he : StrictMono e)
      (z : Slice X s q e) : z.Kills ∧ z.Parts (E.o s) := by
    obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
    obtain ⟨t,ht,hp⟩ := h s
    exact (z.result_iff H ht).mp fun n a =>
      (hp n a).zero hq he (z.converge H hq he _ _ a)
  constructor
  · intro s q e _ hq he cv l₁ l₂ v f hv hd
    obtain ⟨z⟩ := slice cv
    let a : Slot X.d := ⟨l₁,l₂,f,sepP_shrink subset_rfl hd⟩
    have lim := z.lim a v
    rw [(both s hq he z).1 a v hv] at lim
    exact (to_zero (F := fun j => small X s (along q e j) a v)).mpr lim
  · intro _ _ _ _ s q e _ hq he cv l₁ l₂ v μ f hd
    obtain ⟨z⟩ := slice cv
    let a : Slot X.d := ⟨l₁,l₂,f,sepP_shrink subset_rfl hd⟩
    have lim := (z.lim a ((E.o s).der μ v)).add (z.lim (a.diff μ) v)
    rw [(both s hq he z).2 a v μ] at lim
    exact (to_zero (F := fun j => small X s (along q e j) a ((E.o s).der μ v) +
      small X s (along q e j) (a.diff μ) v)).mpr lim

theorem necessity (null : NullInP X) (der : PeriodicDerivative X E)
    (s : Selection P.R) (t : ∀ n, Table n) (ht : ∀ n, Calibrated X s (t n)) :
    Tables X s t := by
  obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
  refine ⟨ht,fun n a => meets_of_refine fun q e hq he => ?_⟩
  obtain ⟨u,v,hu,hv,cv⟩ := refine_words leaves energy s hq he
  obtain ⟨z⟩ := slice cv
  have kill : z.Kills := by
    intro b w hw
    apply tendsto_nhds_unique (z.lim b w)
    apply to_zero.mp
    exact null s _ _ (energy s) (hq.comp hu) (he.comp hv) cv
      b.left b.right w b.f hw (sepP_shrink subset_rfl b.valid)
  have parts : z.Parts (E.o s) := by
    intro b w μ
    apply tendsto_nhds_unique ((z.lim b ((E.o s).der μ w)).add (z.lim (b.diff μ) w))
    apply to_zero.mp
    exact der words l.der mass null s _ _ (energy s) (hq.comp hu) (he.comp hv) cv
      b.left b.right w μ b.f (sepP_shrink subset_rfl b.valid)
  refine ⟨u,v,hu,hv,fun j => ?_⟩
  have lim := z.converge H (hq.comp hu) (he.comp hv) (t n) (t (n+2)) a j
  rw [(z.result_iff H ht).mpr ⟨kill,parts⟩ n a j] at lim
  exact lim

theorem joint_iff : Joint X ↔ NullInP X ∧ PeriodicDerivative X E := by
  refine ⟨of_joint l cl ch words mass fr energy leaves,?_⟩
  rintro ⟨null,der⟩ s
  obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
  choose t ht using H.calibrate
  exact ⟨t, necessity l cl ch words mass fr energy leaves null der s t ht⟩

end

#print axioms SectorGap.Handoff.universal_joint
#print axioms SectorGap.Handoff.of_joint
#print axioms SectorGap.Handoff.necessity
#print axioms SectorGap.Handoff.joint_iff
end SectorGap.Handoff

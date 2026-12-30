import SectorGap.PointVariance
import SectorGap.Leaves

/-!
# From mixed point tests to logarithmic running in the sectors

One scale subsequence works for all the entries and almost every
sector. At that point the one-point subtractions are harmless, even
when the means are different in different sectors.
-/

noncomputable section
open scoped InnerProductSpace Topology
open Filter MeasureTheory GoT LatticeGap LatticeDag LatticeDag.FieldNodes

namespace SectorGap.Point

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}

theorem Scales.transfer (w : Scales) (B : Built S G o M) (F : Sector M.T) (h : Wightman F.theory)
    (Y : Family M.T.L) (hY : ∀ k V, Continues F.theory V (Y k V))
    {ns : ℕ → ℕ} (hn : StrictMono ns)
    (t : ∀ i, Tendsto (fun q => read M Y w.V i (w.r (ns q)) (w.s (ns q)))
      atTop (𝓝 (target w.L i))) : LogRunning F.theory := by
  let V := M.read ∘ w.V
  choose m hm using fun i => vacuum_value h (V i)
  let H : TwoKernels := fun a b z => Y 2 ![V a,V b] z - m a * m b
  have c (a b) : Connected F.theory (V a) (V b) (H a b) :=
    Continues.connected (hY 2 ![V a,V b]) (hm a) (hm b)
  have l (k : Fin 4) :
      Tendsto (fun q => readings H (w.r (ns q)) (w.s (ns q)) k) atTop (𝓝 (values w.L k)) := by
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    let i : Index := (k,a,b)
    have v : Tendsto (fun q => coefficient i (w.r (ns q)) (w.s (ns q)) * (m a * m b))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def,zero_mul] using ((w.vanish i).comp hn.tendsto_atTop).mul_const (m a * m b)
    have z := (t i).sub v
    rw [sub_zero] at z
    have e : M.read ∘ pair w.V i = ![V a,V b] := by
      funext j
      fin_cases j <;> rfl
    refine z.congr fun q => ?_
    change _ = readings H (w.r (ns q)) (w.s (ns q)) i.1 i.2.1 i.2.2
    rw [entry H i,read,e,← mul_sub]
    rfl
  refine ⟨V,H,w.r ∘ ns,w.s ∘ ns,w.L,?_,c,fun _ => w.small_r _,fun _ => w.small_s _,
    w.shrink.comp hn.tendsto_atTop,w.ratio.comp hn.tendsto_atTop,
    w.det,w.block,l 0,l 1,l 2,l 3⟩
  intro i
  change M.read (w.V i) ∈ M.T.dim 6
  rw [B.dim 6]
  exact Submodule.mem_map_of_mem (w.dim i)

theorem Tests.sectors (w : Tests (Profiles.evaluate G) o.star) (B : Built S G o M) (ops : Operators M.T)
    {D : Decomposition M.T} (hD : Decomposes D) (Y : D.Λ → Family M.T.L)
    (laws : ∀ᵐ a ∂D.μ, Wightman (D.F a).theory ∧ ∀ k V, Continues (D.F a).theory V (Y a k V)) :
    ∀ᵐ a ∂D.μ, LogRunning (D.F a).theory := by
  haveI := D.prob
  have refl := w.reflect B ops hD (Y := Y) (laws.mono fun _ h => h.2)
  obtain ⟨ns,hn,good⟩ := refl
  filter_upwards [laws,good] with a ha hg
  exact w.toScales.transfer B (D.F a) ha.1 (Y a) ha.2 hn hg

def All {P : Programme} (E : Euclid P) := ∀ s, Nonempty (Tests (Profiles.evaluate (E.G s)) (E.o s).star)

theorem facts_at {P : Programme} {E : Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : LatticeDag.Ordered.Fields P}
    (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o) :
    LatticeFacts P E ∧ LatticeDag.Xi.SeparatedWords P E := by
  have plain := LatticeDag.Ordered.plain_of_ordered l.renorm l.bounds.grid.pos l.contact l.ordered
  have b : BoundsSplit.Leaves P.R (BoundsSplit.tiedScalar P.R D) D :=
    ⟨l.bounds.grid, l.renorm.conventions,
      BoundsSplit.gridTranslation_of_raw l.bounds.translation l.renorm.shift.translation,
      plain.reflection, plain.filled, plain.mass⟩
  have box := Energy.boxFlux_of_formula b l.flux
  exact ⟨(l.fields.lattice choice box plain.many).facts b l.renorm.shift.translation l.adjoint,
    plain.words choice box⟩

theorem built_at {P : Programme} {E : Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : LatticeDag.Ordered.Fields P}
    (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o) (cl : ClosedLeaves)
    (s : Selection P.R) : Built s.S (E.G s) (E.o s) (P.limit s) :=
  FieldNodes.built (facts_at choice l).1 cl l.chosen s

theorem extra {P : Programme} {E : Euclid P} {D : BoundsSplit.Notes P.tr}
    {X : LatticeGap.Xi.Auxiliary P} {n : Names} {o : LatticeDag.Ordered.Fields P}
    (choice : Energy.Choice P.tr) (l : SectorPart P E D X n o) (cl : ClosedLeaves)
    (tests : All E) : Extra P LogRunning := by
  intro c4 tie fields loc lor susy stress s e dec hd
  have ops : Operators (P.limit s).T :=
    ⟨(fields s).2, loc s e, (lor s e).2, (susy s e).2, stress s e⟩
  obtain ⟨Y,laws,_⟩ := averages P c4 tie fields loc lor susy stress s e dec hd
  obtain ⟨w⟩ := tests s
  exact w.sectors (built_at choice l cl s) ops hd Y laws

end SectorGap.Point

#print axioms SectorGap.Point.Scales.transfer
#print axioms SectorGap.Point.facts_at
#print axioms SectorGap.Point.Tests.sectors
#print axioms SectorGap.Point.built_at
#print axioms SectorGap.Point.extra

import SectorGap.Leaves

/-!
# The identical ordered limit at exactly zero gluino mass

Keep the fixed-period convergence in Ordered.near_massZero, before the
weakening to Tiny. Transport the complete selections, including the
inner limits, in both directions. In the application, the massless
renormalization is the one that names the plus polynomial on the nose.
-/

noncomputable section
open Filter Topology MeasureTheory GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit

namespace SectorGap

variable {tr tr' : Trajectory} {R : Renormalization tr} {R' : Renormalization tr'}

/-- At sufficiently large fixed periods the two centered words have
the same cutoff limit, whenever either has one. -/
def Agrees (R : Renormalization tr) (R' : Renormalization tr') : Prop :=
  ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), TimeOrdered f →
    ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V f - R'.corr i N V f) atTop (𝓝 0)

theorem Agrees.symm (h : Agrees R R') : Agrees R' R := by
  intro k V f hf
  filter_upwards [h k V f hf] with i hi
  simpa only [neg_sub, neg_zero] using hi.neg

theorem Agrees.sub (h : Agrees R R') {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    Agrees (R.sub p c hp hc) (R'.sub p c hp hc) := by
  intro k V f hf
  filter_upwards [hp.tendsto_atTop.eventually (h k V f hf)] with i hi
  exact hi.comp hc.tendsto_atTop

theorem Agrees.inner (h : Agrees R R') {k : ℕ} {V : Fin k → Label} {f : Fin k → Test}
    (hf : TimeOrdered f) {b : ℕ → ℂ}
    (l : ∀ᶠ i in atTop, Tendsto (fun N => R.corr i N V f) atTop (𝓝 (b i))) :
    ∀ᶠ i in atTop, Tendsto (fun N => R'.corr i N V f) atTop (𝓝 (b i)) := by
  filter_upwards [l, h k V f hf] with i hi di
  simpa only [sub_sub_cancel, sub_zero] using hi.sub di

theorem Agrees.limit (h : Agrees R R') {S : Schwinger} (l : LimitIs R S) : LimitIs R' S := by
  obtain ⟨box,l⟩ := l
  refine ⟨box, fun k V f hf => ?_⟩
  obtain ⟨i,o⟩ := l k V f hf
  exact ⟨h.inner (b := fun j => box j k V f) hf i, o⟩

/-- No new choices of periods, cutoffs or Schwinger functions. -/
def Agrees.equiv (h : Agrees R R') : Selection R ≃ Selection R' where
  toFun s := ⟨s.p, s.c, s.hp, s.hc, s.S, (h.sub s.hp s.hc).limit s.limit⟩
  invFun s := ⟨s.p, s.c, s.hp, s.hc, s.S, (h.symm.sub s.hp s.hc).limit s.limit⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem Agrees.transport (h : Agrees R R') {v : Vacua} (l : IsLatticeLimit R v) :
    IsLatticeLimit R' v := by
  refine ⟨?_, l.continues, l.onto, l.dim, l.star, l.bounded, l.null⟩
  obtain ⟨box,lim⟩ := l.converges
  refine ⟨box, fun k V f hf => ?_⟩
  obtain ⟨i,o⟩ := lim k V f hf
  exact ⟨h.inner (b := fun j => box j k V f) hf i, o⟩

theorem Agrees.same (h : Agrees R R') (v : Vacua) : IsLatticeLimit R v ↔ IsLatticeLimit R' v :=
  ⟨h.transport, h.symm.transport⟩

variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}

abbrev zeroRen (X : LatticeGap.Xi.Auxiliary P) := Ordered.atZero X.R0

/-- Use the boundedness of words and the *plain* mass comparison
deduced from the ordered one. This is the last step in the proof of
Ordered.plain_of_ordered with the fixed-period information retained. -/
theorem agree_of_plain {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {n : FieldNodes.Names} (renorm : OneMap.Renorm X D)
    (plain : Ordered.PlainLeaves X D E n) : Agrees P.R (zeroRen X) := by
  have hC := renorm.conventions
  have hs := fun i N V (c : ℂ) f => (hC.linear i N V).map_smul c f
  have near := Ordered.near_massZero (LatticeMap.vacuumNonzero P) (Ordered.vac_zero P) hC.span
    (Ordered.tiedScalar_smul P.R D hs) hs plain.mass (Ordered.bounded_many plain.many)
  unfold zeroRen
  rw [Ordered.atZero_eq renorm.atZero]
  intro k V f hf
  have sep : LatticeGap.Xi.SepA (LatticeGap.Xi.tests (List.ofFn fun j => (V j, f j))) := by
    simpa only [LatticeGap.Xi.tests, List.map_ofFn, Function.comp_def] using LatticeGap.Xi.TimeOrdered.sepA hf
  simpa only [LatticeDag.Xi.corrA_ofFn] using near _ sep

theorem fixed_period {E : FieldNodes.Euclid P} {D : BoundsSplit.Notes P.tr}
    {n : FieldNodes.Names} {o : Ordered.Fields P} (l : SectorPart P E D X n o) :
    Agrees P.R (zeroRen X) :=
  agree_of_plain l.renorm (Ordered.plain_of_ordered l.renorm l.bounds.grid.pos l.contact l.ordered)

/-- Every selection at zero mass is represented with exactly its own
indices and moments, even if it was initially specified at mass zero. -/
theorem back_at_zero (h : Agrees P.R (zeroRen X)) (t : Selection (zeroRen X)) :
    ∃ s : Selection P.R, s.p = t.p ∧ s.c = t.c ∧ s.S = t.S ∧ h.equiv s = t :=
  ⟨h.equiv.symm t, rfl, rfl, rfl, h.equiv.apply_symm_apply t⟩

end SectorGap

#print axioms SectorGap.Agrees.sub
#print axioms SectorGap.Agrees.inner
#print axioms SectorGap.Agrees.limit
#print axioms SectorGap.Agrees.equiv
#print axioms SectorGap.Agrees.transport
#print axioms SectorGap.Agrees.same
#print axioms SectorGap.agree_of_plain
#print axioms SectorGap.fixed_period
#print axioms SectorGap.back_at_zero

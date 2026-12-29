import XuGap.WardAdmissible

/-!
# Full external measurement and contacts against the original Haar law

A slot may carry a pre-overlap equation row, an ordinary row, or both.
The birth matrix is shared. Equal rows at different positions are retained.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

structure Sources (r : XuGap.ActualU1FiniteRegulator) (I : Type) where
  f : r.gaugeConfig → I → Test r.slots
  v : r.gaugeConfig → I → Test r.slots
  n : r.gaugeConfig → I → I → ℂ
  hf : ∀ i, Covered r (fun U => f U i)
  hv : ∀ i, Covered r (fun U => v U i)
  hn : ∀ i j, Covered r (fun U => n U i j)
  skew : ∀ U i j, n U i j = -n U j i

end XuGap.Measured
namespace XuGap.Measured.Sources

variable {r : XuGap.ActualU1FiniteRegulator} {I : Type} (s : Sources r I)

/-- A link-dependent external coefficient acting on the entire polynomial. -/
def action (l : List I) (x : Word r) : Word r := fun U =>
  (physicalFrame r.geometry.n).observe (s.f U) (s.v U) (s.n U) (x U) l

def hit (g : SourceRow r) (i : I) (U : r.gaugeConfig) : ℂ :=
  (physicalFrame r.geometry.n).hit (s.f U) (s.v U) (g U) (dxRow r g U) i

def phase (g : SourceRow r) (l : List I) (i : Fin l.length) (U : r.gaugeConfig) : ℂ :=
  (-1:ℂ) ^ i.val * s.hit g (l.get i) U

/-- The contact reads a pre-D row through DC⁻¹ and a physical row through C⁻¹. -/
theorem exact_hit (g : SourceRow r) (i : I) (U : r.gaugeConfig) :
    s.hit g i U =
      (g U ᵥ* (overlap U * (-charge))) ⬝ᵥ s.f U i +
      (g U ᵥ* (-charge)) ⬝ᵥ s.v U i :=
  hit_row (overlap U) charge_transpose (g U) (s.f U i) (s.v U i)

theorem action_domain (l : List I) {x : Word r} (hx : Span (actualDomain r) x) :
    Span (actualDomain r) (s.action l x) :=
  Span.observe s.f s.v s.n s.hf s.hv s.hn hx l

theorem hit_domain {g : SourceRow r} (hg : Covered r g) (i : I) :
    Covered r (s.hit g i) :=
  (actualDomain r).add
    ((actualDomain r).pair (u := dxRow r g) (v := fun U => s.f U i) (covered_dx r hg) (s.hf i))
    ((actualDomain r).pair (u := g) (v := fun U => s.v U i) hg (s.hv i))

theorem phase_domain {g : SourceRow r} (hg : Covered r g) (l : List I) (i : Fin l.length) :
    Covered r (s.phase g l i) :=
  covered_product r (fun _ => (-1:ℂ)^i.val) (s.hit g (l.get i))
    (continuous_covered r continuous_const) (s.hit_domain hg _)

def reading (x : Word r) (c : r.gaugeConfig → ℂ) (l : List I) (U : r.gaugeConfig) : ℂ :=
  c U * state r U (s.action l x U)

def integral (x : Word r) (c : r.gaugeConfig → ℂ) (l : List I) (S : Set r.gaugeConfig) : ℂ :=
  ∫ U in S, s.reading x c l U ∂linkMeasure r.geometry.n

variable {x : Word r} {g : SourceRow r} {c : r.gaugeConfig → ℂ}

theorem raw (hx : Span (actualDomain r) x) (hc : Covered r c) (l : List I) :
    RawSum r (s.reading x c l) :=
  (s.action_domain l hx).raw_sum.multiply c hc

/-- A genuine integral on each cut, including cuts through the zero modes. -/
theorem integrable (hx : Span (actualDomain r) x) (hc : Covered r c) (l : List I)
    (S : Set r.gaugeConfig) : IntegrableOn (s.reading x c l) S (linkMeasure r.geometry.n) :=
  (s.raw hx hc l).integrable S

theorem flags (hx : Span (actualDomain r) x) (hc : Covered r c) (l : List I)
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (A i)) :
    s.integral x c l Set.univ =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, s.integral x c l (indexSector r k j ∩ patternSet r A p) :=
  (s.raw hx hc l).flags A hm

/-- No invertibility or generic rank hypothesis, including at a coincident row. -/
theorem reading_ward (x : Word r) (g : SourceRow r) (c : r.gaugeConfig → ℂ)
    (l : List I) (U : r.gaugeConfig) :
    s.reading (fun V => dirac V (g V) (x V)) c l U =
      ∑ i : Fin l.length,
        s.reading x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) U := by
  have hw := (physicalFrame r.geometry.n).observe_ward (s.f U) (s.v U) (s.n U)
    (g U) (dxRow r g U) (state r U) (state_dirac (r := r) U (g U)) l (x U)
  rw [mark_positions] at hw
  unfold reading action
  unfold dirac
  unfold dxRow at hw
  rw [hw,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul,← mul_assoc]
  rfl

theorem contact_raw (hx : Span (actualDomain r) x) (hg : Covered r g) (hc : Covered r c)
    (l : List I) (i : Fin l.length) :
    RawSum r (s.reading x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val)) :=
  s.raw hx (covered_product r c _ hc (s.phase_domain hg l i)) _

theorem integral_ward (hx : Span (actualDomain r) x) (hg : Covered r g) (hc : Covered r c)
    (l : List I) (S : Set r.gaugeConfig) :
    s.integral (fun U => dirac U (g U) (x U)) c l S =
      ∑ i : Fin l.length,
        s.integral x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) S := by
  have t (i : Fin l.length) (_ : i ∈ univ) :
      Integrable (s.reading x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val))
        ((linkMeasure r.geometry.n).restrict S) :=
    (s.contact_raw hx hg hc l i).integrable S
  unfold integral
  simp only [reading_ward]
  exact integral_finset_sum univ t

/-- A nonzero integral requires one specific occurrence with a nonzero
hit and a surviving undivided measurement on a common set of positive measure. -/
theorem necessary (hx : Span (actualDomain r) x) (hg : Covered r g) (hc : Covered r c)
    (l : List I) (S : Set r.gaugeConfig)
    (h : s.integral (fun U => dirac U (g U) (x U)) c l S ≠ 0) :
    ∃ i : Fin l.length,
      s.integral x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val) S ≠ 0 ∧
      0 < ((linkMeasure r.geometry.n).restrict S) {U |
        gaugeDensity r.beta U ≠ 0 ∧ c U ≠ 0 ∧ s.hit g (l.get i) U ≠ 0 ∧
        occupiedPhi r U (s.action (l.eraseIdx i.val) x U) ≠ 0} := by
  rw [s.integral_ward hx hg hc l S] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  refine ⟨i,hi,?_⟩
  apply positive_support _ (F :=
    s.reading x (fun V => c V * s.phase g l i V) (l.eraseIdx i.val)) _ hi
  intro U hU
  have ha : gaugeDensity r.beta U ≠ 0 :=
    fun e => hU ((s.contact_raw hx hg hc l i).off_support U e)
  simp only [reading,state,weighted_apply,phase,mul_ne_zero_iff] at hU
  exact ⟨ha,hU.1.1,hU.1.2.2,hU.2.2⟩

#print axioms XuGap.Measured.Sources
#print axioms XuGap.Measured.Sources.action
#print axioms XuGap.Measured.Sources.hit
#print axioms XuGap.Measured.Sources.phase
#print axioms XuGap.Measured.Sources.exact_hit
#print axioms XuGap.Measured.Sources.action_domain
#print axioms XuGap.Measured.Sources.hit_domain
#print axioms XuGap.Measured.Sources.phase_domain
#print axioms XuGap.Measured.Sources.reading
#print axioms XuGap.Measured.Sources.integral
#print axioms XuGap.Measured.Sources.raw
#print axioms XuGap.Measured.Sources.integrable
#print axioms XuGap.Measured.Sources.flags
#print axioms XuGap.Measured.Sources.reading_ward
#print axioms XuGap.Measured.Sources.contact_raw
#print axioms XuGap.Measured.Sources.integral_ward
#print axioms XuGap.Measured.Sources.necessary

end XuGap.Measured.Sources

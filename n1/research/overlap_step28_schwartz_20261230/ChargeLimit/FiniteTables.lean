import ChargeLimit.TableMean

/-! Finitely many different ordered tables, up to null sets. Neither
the parameter space nor its sigma algebra needs to be discrete. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped SchwartzMap
namespace ChargeLimit.Ordered
open Physical GNS

structure Observation where
  arity : ℕ
  labels : Fin arity → Paper.Field
  test : 𝓢(Points arity,ℂ)
  ordered : TimeOrdered test

def Data.key (E : Data) (q : Observation) : ℂ := E.get q.labels q.test

lemma key_eq {D E : Data} : D.key = E.key ↔ ∀ k, Agrees D E k :=
  ⟨fun h k l f hf => congrFun h ⟨k,l,f,hf⟩,fun h => funext fun q =>
    h q.arity q.labels q.test q.ordered⟩

variable {S : Type} [MeasurableSpace S] {P : Measure S} {D : S → Data} {L : Regulators}

def FiniteTables (P : Measure S) (D : S → Data) : Prop :=
  ∃ U : Set (Observation → ℂ), U.Finite ∧ ∀ᵐ s ∂P, (D s).key ∈ U

theorem finite_tables [Finite S] (P : Measure S) (D : S → Data) : FiniteTables P D :=
  ⟨range fun s => (D s).key,finite_range _,Eventually.of_forall fun s => mem_range_self s⟩

lemma SignedLimits.measurable_class (h : SignedLimits L P D) (hf : FiniteTables P D)
    (r : Observation → ℂ) : NullMeasurableSet {s | (D s).key = r} P := by
  obtain ⟨U,hU,hu⟩ := hf
  let J := {u : ↥U // u.val ≠ r}
  haveI := hU.to_subtype
  choose q hq using fun i : J => Function.ne_iff.mp i.property
  let cell (i : J) := {s | (D s).key (q i) = r (q i)}
  have he (i : J) : NullMeasurableSet (cell i) P :=
    (h.limits (q i).labels (q i).test (q i).ordered).1.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton (r (q i)))
  apply (NullMeasurableSet.iInter he).congr
  filter_upwards [hu] with s hs
  apply propext
  change s ∈ ⋂ i, cell i ↔ (D s).key = r
  rw [Set.mem_iInter]
  refine ⟨fun g => ?_,fun g i => ?_⟩
  · by_contra hn
    let j : J := ⟨⟨(D s).key,hs⟩,hn⟩
    exact hq j (g j)
  · change (D s).key = r at g
    exact congrFun g _

/-- Work with representatives that satisfy every a.e. property
specified at the time of selection. -/
theorem SignedLimits.list_tables (h : SignedLimits L P D) (hf : FiniteTables P D)
    {A : S → Prop} (ha : ∀ᵐ s ∂P, A s) :
    ∃ (ι : Type) (_ : Fintype ι) (R : ι → S) (p : ι → ℂ),
      (∀ i, A (R i)) ∧ (∀ᵐ s ∂P, ∃ i, ∀ k, Agrees (D s) (D (R i)) k) ∧
      ∀ G : Data → ℂ, (∀ E F, (∀ k, Agrees E F k) → G E = G F) →
        MeanValue P (fun s => G (D s)) (∑ i, p i * G (D (R i))) := by
  classical
  haveI := h.probability
  obtain ⟨U,hU,hu⟩ := hf
  let V := {u ∈ U | ∃ s, A s ∧ (D s).key = u}
  haveI : Fintype (↥V) := (hU.subset (show V ⊆ U from fun _ he => he.1)).fintype
  choose R hR hr using fun i : ↥V => i.property.2
  let cell (i : ↥V) := {s | (D s).key = i.val}
  let p (i : ↥V) := (P.real (cell i):ℂ)
  have hv : ∀ᵐ s ∂P, (D s).key ∈ V :=
    (hu.and ha).mono fun s hs => ⟨hs.1,s,hs.2,rfl⟩
  refine ⟨↥V,inferInstance,R,p,hR,?_,?_⟩
  · filter_upwards [hv] with s hs
    exact ⟨⟨_,hs⟩,key_eq.mp (hr ⟨_,hs⟩).symm⟩
  intro G hg
  let F (i : ↥V) := (cell i).indicator (fun _ : S => G (D (R i)))
  have hh (i : ↥V) : MeanValue P (F i) (p i * G (D (R i))) := by
    have hm : NullMeasurableSet (cell i) P := h.measurable_class ⟨U,hU,hu⟩ _
    refine ⟨(integrable_const _).indicator₀ hm,?_⟩
    unfold F
    rw [integral_indicator₀ hm,setIntegral_const,Complex.real_smul]
  have he : (fun s => ∑ i, F i s) =ᵐ[P] fun s => G (D s) := by
    filter_upwards [hv] with s hs
    let j : ↥V := ⟨(D s).key,hs⟩
    change ∑ i, F i s = G (D s)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · exact (Set.indicator_of_mem (show s ∈ cell j from rfl) _).trans (hg _ _ (key_eq.mp (hr j)))
    · intro i _ hne
      exact Set.indicator_of_notMem (show s ∉ cell i from fun h' => hne (Subtype.ext (Eq.symm h'))) _
  have hx := MeanValue.sum Finset.univ (fun i _ => hh i)
  exact ⟨hx.integrable.congr he,(integral_congr_ae he.symm).trans hx.mean⟩

end ChargeLimit.Ordered

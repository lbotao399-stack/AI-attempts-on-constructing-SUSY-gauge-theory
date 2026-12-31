import ChargeLimit.PointRead

/-! A numerical continuation and boundary test on the ordered data
alone. Its inputs do not include a Hilbert space, operator domain or
analytic continuation to choose. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology SchwartzMap InnerProductSpace
namespace ChargeLimit.Ordered
open Physical

variable {k : ℕ} {T : QuantumTheory} {D E : Data} {ε : ℝ}

lemma shifted_inside (he : 0 < ε) (x : Points k) : shifted ε x ∈ tube k := by
  rw [← path_end he (norm_nonneg x)]
  exact path_tube he (norm_nonneg x) _ le_rfl

lemma provides_congr (l : Fin k → Paper.Field) {F G : ComplexPoints k → ℂ}
    (h : Provides D l F) (hg : Set.EqOn G F (tube k)) : Provides D l G := by
  refine ⟨h.1.congr hg,fun f hf => ?_⟩
  rw [h.2 f hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · simp only [hg ((chamber_iff _).mp (hf.2 hx))]
  · simp [image_eq_zero_of_notMem_tsupport hx]

def Data.smeared (D : Data) (l : Fin k → Paper.Field) (h : Fin k → Test) (ε : ℝ) : ℂ :=
  ∫ x : Points k, (∏ j, h j (x j)) * D.extension l (shifted ε x)

def Data.moment (D : Data) (w : Word) : ℂ :=
  limUnder (𝓝[>] (0:ℝ)) (D.smeared (fun i => (w.get i).1) (fun i => (w.get i).2))

def vacuumNumber (V : Kinematics T) (w : Word) := ⟪T.vacuum,(vec V w : T.H)⟫_ℂ

structure Regular (D : Data) : Prop where
  provides : ∀ {k} (l : Fin k → Paper.Field), Provides D l (D.extension l)
  boundary : ∀ {k} (l : Fin k → Paper.Field) (h : Fin k → Test),
    (∀ ε > 0, Integrable fun x : Points k =>
      (∏ j, h j (x j)) * D.extension l (shifted ε x)) ∧
    Tendsto (D.smeared l h) (𝓝[>] 0) (𝓝 (D.moment (List.ofFn fun j => (l j,h j))))

lemma Agrees.moment (w : Word) (h : Agrees D E w.length) : D.moment w = E.moment w := by
  unfold Data.moment
  refine congrArg (limUnder (𝓝[>] (0:ℝ))) ?_
  funext ε
  simp only [Data.smeared,h.extension]

variable (W : IsWightman T) (l : Fin k → Paper.Field) (h : Fin k → Test)
include W

lemma raw_boundary :
    (∀ ε > 0, Integrable fun x : Points k =>
      (∏ j, h j (x j)) * (sector T).extension l (shifted ε x)) ∧
    Tendsto ((sector T).smeared l h) (𝓝[>] 0)
      (𝓝 (vacuumNumber (kin W) (List.ofFn fun j => (l j,h j)))) := by
  obtain ⟨hi,ht⟩ := W.boundary l h
  have he (ε : ℝ) (he : 0 < ε) (x : Points k) :
      (sector T).extension l (shifted ε x) = T.continued l (shifted ε x) :=
    (sector_provides W l).eq (shifted_inside he x)
  constructor
  · intro ε hε
    simp_rw [he ε hε]
    exact hi ε hε
  · rw [vacuumNumber,vec,product_word]
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [Data.smeared,he ε hε]

theorem sector_moment (w : Word) : (sector T).moment w = vacuumNumber (kin W) w := by
  have ht := (raw_boundary W (fun i => (w.get i).1) (fun i => (w.get i).2)).2.limUnder_eq
  simpa only [Data.moment,Prod.mk.eta,List.ofFn_get] using ht

theorem regular : Regular (sector T) where
  provides l := provides_congr l (sector_provides W l) (sector_provides W l).eq
  boundary l h := by
    rw [sector_moment W]
    exact raw_boundary W l h

end ChargeLimit.Ordered

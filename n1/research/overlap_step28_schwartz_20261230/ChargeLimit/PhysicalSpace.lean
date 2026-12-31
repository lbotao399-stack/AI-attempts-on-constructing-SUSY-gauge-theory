import ChargeLimit.Plateau

/-! The ambient theory need not have a cyclic vector for the listed
fields. This section takes place *before* restricting the Hilbert space. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

/-- Algebraic domain of field words, as a submodule of the ambient domain. -/
def polynomials (W : Kinematics T) : Submodule ℂ T.domain :=
  Submodule.span ℂ (Set.range fun w => product T w (vacuum W))

def physical (W : Kinematics T) : Submodule ℂ T.H :=
  ((polynomials W).map T.domain.subtype).topologicalClosure

variable {W : Kinematics T}

lemma word_mem (W : Kinematics T) (w : Word) : product T w (vacuum W) ∈ polynomials W :=
  Submodule.subset_span ⟨w,rfl⟩

lemma vacuum_mem (W : Kinematics T) : vacuum W ∈ polynomials W := word_mem W []

lemma physical_mem {u : T.domain} (hu : u ∈ polynomials W) : (u:T.H) ∈ physical W :=
  Submodule.le_topologicalClosure _ ⟨u,hu,rfl⟩

lemma field_mem (l : Paper.Field) (f : Test) {u : T.domain} (hu : u ∈ polynomials W) :
    T.field l f u ∈ polynomials W := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact word_mem W ((l,f)::w)
  | zero => rw [map_zero]; exact (polynomials W).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (polynomials W).add_mem hu hv
  | smul z u _ hu => rw [map_smul]; exact (polynomials W).smul_mem _ hu

lemma product_mem (w : Word) {u : T.domain} (hu : u ∈ polynomials W) :
    product T w u ∈ polynomials W := by
  induction w with
  | nil => exact hu
  | cons e w ih => exact field_mem e.1 e.2 ih

lemma OddForm.mem {F : Test → Op T} (h : OddForm T F) (f : Test)
    {u : T.domain} (hu : u ∈ polynomials W) : F f u ∈ polynomials W := by
  induction h generalizing f with
  | zero => exact (polynomials W).zero_mem
  | field l _ => exact field_mem l f hu
  | add _ _ ih ik => exact (polynomials W).add_mem (ih f) (ik f)
  | smul z _ ih => exact (polynomials W).smul_mem z (ih f)
  | conj _ ih => exact ih _

/-- Loss of the vacuum part is separate from membership. A strong limit
of differences exists even without the zero-energy estimate. -/
theorem Current.limit_before_restriction (K : Current T) (W : Kinematics T) (G : Energy T)
    (w : Word) :
    ∃ x ∈ physical W, ∀ h : Profile, Tendsto (fun n =>
      (bracket (K.J h n) (product T w) (sign (grade w)) (vacuum W) : T.H)) atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := bracket_limit (vacuum W) (word_acts W G w).1 (K.stable W w)
    (fun h => (K.odd 3).acts G h.rescaled.grows)
    (fun h => (K.odd 3).acts G h.rescaled.grows.next)
  refine ⟨x,?_,hx⟩
  exact bracket_mem (Submodule.isClosed_topologicalClosure _) (hx standard)
    (fun n => physical_mem ((K.odd 3).mem (standard n) (word_mem W w)))
    (fun n => physical_mem (product_mem w ((K.odd 3).mem (standard n) (vacuum_mem W))))

def CompactWord (w : Word) : Prop := ∀ e ∈ w, HasCompactSupport (⇑e.2)

lemma truncated_compact (n : ℕ) (w : Word) : CompactWord (truncate n w) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact (isCompact_closedBall (0:X) (2*radius n)).of_isClosed_subset
    (isClosed_tsupport _) (cut_support n a.2)

lemma word_plateau (K : Current T) (W : Kinematics T) (h : Profile) :
    ∃ C : ℝ, ∀ n i j : ℕ, C * radius n ≤ length i → C * radius n ≤ length j →
      ∀ w : Word, ∀ u : T.domain,
        bracket (K.J h i) (product T (truncate n w)) (sign (grade w)) u =
        bracket (K.J h j) (product T (truncate n w)) (sign (grade w)) u := by
  obtain ⟨C,hC⟩ := K.plateau W h h
  refine ⟨C*2,?_⟩
  intro n i j hi hj w
  rw [mul_assoc] at hi hj
  induction w with
  | nil => intro u; simp [bracket,sign,grade,truncate,product]
  | cons e w ih =>
    intro u
    rcases e with ⟨l,f⟩
    have hf := hC _ (by linarith [radius_one n]) i j hi hj l _ (Within.cut n f)
    have he (m : ℕ) :
        bracket (K.J h m) (product T (truncate n ((l,f)::w))) (sign (grade ((l,f)::w))) u =
        bracket (K.J h m) (T.field l (cut n f)) (sign (parity l))
          (product T (truncate n w) u) +
        sign (parity l) • T.field l (cut n f)
          (bracket (K.J h m) (product T (truncate n w)) (sign (grade w)) u) := by
      simp only [truncate,List.map_cons,product,grade,sign_xor,bracket,Module.End.mul_apply,
        map_sub,map_smul,smul_sub,mul_smul]
      abel
    rw [he,he j,hf,ih]

/-- Information about a separately constructed Step 19 charge. A single
fixed reference profile and eventual equality on each *fixed compact*
word suffice. There is no uniformity in the word in this assumption. -/
structure CompactAction (W : Kinematics T) (G : Energy T) (K : Current T)
    (Q : T.domain →ₗ[ℂ] T.H) : Prop where
  bound : ∃ k C, 0 ≤ C ∧ ∀ u, ‖Q u‖ ≤ C * G.E.q k u
  compact : ∀ w, CompactWord w → ∀ᶠ i in atTop,
    (bracket (K.J standard i) (product T w) (sign (grade w)) (vacuum W) : T.H) =
      Q (product T w (vacuum W))

variable {G : Energy T} {K : Current T} {Q : T.domain →ₗ[ℂ] T.H}

theorem CompactAction.on_diagonal (a : CompactAction W G K Q) (w : Word) :
    ∀ᶠ n in atTop,
      (bracket (K.J standard n) (product T (truncate n w)) (sign (grade w)) (vacuum W) : T.H) =
      Q (product T (truncate n w) (vacuum W)) := by
  obtain ⟨C,hC⟩ := word_plateau K W standard
  filter_upwards [fits C] with n hn
  obtain ⟨i,hi,he⟩ := ((length_top.eventually (eventually_ge_atTop (C * radius n))).and
    (a.compact _ (truncated_compact n w))).exists
  rw [hC n n i hn hi,← grade_truncate n w]
  exact he

/-- The independently constructed charge agrees on all Schwartz words
with the strong commutator construction, without any vacuum estimate. -/
theorem CompactAction.on_schwartz (a : CompactAction W G K Q) (w : Word) (h : Profile) :
    Tendsto (fun n => (bracket (K.J h n) (product T w) (sign (grade w)) (vacuum W) : T.H))
      atTop (𝓝 (Q (product T w (vacuum W)))) := by
  obtain ⟨x,_,hx⟩ := K.limit_before_restriction W G w
  obtain ⟨k,C,hC,hb⟩ := a.bound
  have hq : Tendsto (fun n => Q (product T (truncate n w) (vacuum W)))
      atTop (𝓝 (Q (product T w (vacuum W)))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hg := (word_acts W G w).1.on_const (vacuum W) |>.rapid k
    have hz := hg.growth_mul (fun n => apply_nonneg _ _) (Growth.const C)
    apply (Rapid.mono hz _).vanish (fun _ => norm_nonneg _)
    intro n
    rw [← map_sub]
    exact hb _
  have he := bracket_rapid (vacuum W) (sign (grade w)) (word_acts W G w).1
    ((K.odd 3).acts G standard.rescaled.grows)
  have ht := (tendsto_zero_iff_norm_tendsto_zero.mpr
    (he.vanish fun _ => norm_nonneg _)).add (hx standard)
  simp only [Current.J,sub_add_cancel,zero_add] at ht
  have hu := tendsto_nhds_unique (ht.congr' (a.on_diagonal w)) hq
  exact hu ▸ hx h

theorem CompactAction.physical_image (a : CompactAction W G K Q) {u : T.domain}
    (hu : u ∈ polynomials W) : Q u ∈ physical W := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    obtain ⟨v,hv,he⟩ := K.limit_before_restriction W G w
    rwa [tendsto_nhds_unique (he standard) (a.on_schwartz w standard)] at hv
  | zero => rw [map_zero]; exact (physical W).zero_mem
  | add u v _ _ hu hv => rw [map_add]; exact (physical W).add_mem hu hv
  | smul z u _ hu => rw [map_smul]; exact (physical W).smul_mem _ hu

end ChargeLimit.Physical

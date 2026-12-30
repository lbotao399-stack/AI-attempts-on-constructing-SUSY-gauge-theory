import ProductTelescope

/-! Exact compact-support version of the source modulus required in
Translations §3. The only shared estimate is on the already-subtracted
source at all profiles on a fixed enlarged box (Limits (1)/(8)). -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Jet
open Step18.Canonical Step17Prep.Product Step17Prep.Exponent Step17Prep.Log
open Step17Prep.TranslationAverage Step17Prep.JointDensity Filter
open scoped SchwartzMap Topology BigOperators

def compactWord (w : List Letter) : Prop :=
  ∀ a∈w, HasCompactSupport (a.test : Configuration 1 → ℂ)

def enlargedWord (a0 : ℝ) : List Letter → Set (Configuration 1)
  | [] => ∅
  | a::w => enlargedSupport a0 a.test ∪ enlargedWord a0 w

theorem enlargedWord_compact (a0 : ℝ) (w : List Letter) (hw : compactWord w) :
    IsCompact (enlargedWord a0 w) := by
  induction w with
  | nil => exact isCompact_empty
  | cons a w ih =>
    exact (enlargedSupport_compact a0 a.test (hw a (by simp))).union
      (ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)))

theorem enlargedWord_includes (a0 : ℝ) (w : List Letter) (b : Letter) (hb : b∈w) :
    enlargedSupport a0 b.test⊆enlargedWord a0 w := by
  induction w with
  | nil => simp at hb
  | cons a w ih =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Set.subset_union_left
    · exact (ih hb).trans Set.subset_union_right

theorem translated_support_enlarged (a0 : ℝ) (w : List Letter) (b : Letter)
    (hb : b∈w) (x : Coordinates) (hx : x∈cell a0) :
    tsupport (translateLetter (WithLp.toLp 2 x) b).test⊆enlargedWord a0 w :=
  (translate_support_subset a0 b.test x hx).trans (enlargedWord_includes a0 w b hb)

/-- A uniform upper bound for every fixed profile through order m+1, chosen
only from the given word; >=1 handles the vacuum and all zero profiles. -/
def maxJet (m : ℕ) : List Letter → ℝ
  | [] => 1
  | a::w => max (jet m a.test) (max (jet (m+1) a.test) (maxJet m w))

theorem one_le_maxJet (m : ℕ) (w : List Letter) : 1≤maxJet m w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih.trans ((le_max_right _ _).trans (le_max_right _ _))

theorem jets_le_maxJet (m : ℕ) (w : List Letter) (a : Letter) (ha : a∈w) :
    jet m a.test≤maxJet m w ∧ jet (m+1) a.test≤maxJet m w := by
  induction w with
  | nil => simp at ha
  | cons b w ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _)⟩
    · obtain ⟨h₁,h₂⟩ := ih ha
      exact ⟨h₁.trans ((le_max_right _ _).trans (le_max_right _ _)),
        h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The two-variable support-and-jet condition of the telescope already holds
for the literal common source translations of every letter. -/
theorem translated_telescope_input (a0 : ℝ) (m : ℕ) (w : List Letter)
    (x y : Coordinates) (hx : x∈cell a0) (hy : y∈cell a0) (a : Letter) (ha : a∈w) :
    tsupport (translateLetter (WithLp.toLp 2 x) a).test⊆enlargedWord a0 w ∧
    tsupport (translateLetter (WithLp.toLp 2 y) a).test⊆enlargedWord a0 w ∧
    jet m (translateLetter (WithLp.toLp 2 x) a).test≤maxJet m w ∧
    jet m (translateLetter (WithLp.toLp 2 y) a).test≤maxJet m w ∧
    jet m ((translateLetter (WithLp.toLp 2 x) a).test-(translateLetter (WithLp.toLp 2 y) a).test)
      ≤ maxJet m w * ‖(WithLp.toLp 2 x : Paper.Space)-WithLp.toLp 2 y‖ := by
  obtain ⟨h₁,h₂⟩ := jets_le_maxJet m w a ha
  refine ⟨translated_support_enlarged a0 w a ha x hx,translated_support_enlarged a0 w a ha y hy,
    (jet_translate_le m _ _).trans h₁, (jet_translate_le m _ _).trans h₁, ?_⟩
  exact (jet_translate_sub_le m _ _ a.test).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

/-- Exact compact version of the physical uniform local estimate: one
eventual C and order m per given physical label list and support set. Only
the original normalized old-Z family appears. -/
def LocalJetFamily (Zn : ℕ → Coeff Letter) : Prop :=
  ∀ labels K, IsCompact K → ∃ m : ℕ, ∃ C : ℝ, 0≤C ∧
    ∀ᶠ n in atTop, FixedWordBound (Zn n) labels K (jet m) C

/-- A common quantitative Lipschitz constant in physical displacement and a
common uniform norm bound, derived from the actual fixed-word jet estimate.
No joint hierarchy, connected log, or difference modulus is assumed here. -/
theorem translated_local_bounds (a0 : ℝ) (Zn : ℕ → Coeff Letter)
    (hlin : ∀ n,ProfileLinear (Zn n)) (hB : LocalJetFamily Zn)
    (w : List Letter) (hw : compactWord w) :
    ∃ B L : ℝ, 0≤B ∧ 0≤L ∧ ∀ᶠ n in atTop,
      (∀ x∈cell a0, ‖translatedCoeff (Zn n) x w‖≤B) ∧
      (∀ x∈cell a0, ∀ y∈cell a0,
         dist (translatedCoeff (Zn n) x w) (translatedCoeff (Zn n) y w)
          ≤ L * ‖(WithLp.toLp 2 x : Paper.Space)-WithLp.toLp 2 y‖) := by
  obtain ⟨m,C,hC,hBn⟩ := hB (w.map Letter.label) (enlargedWord a0 w) (enlargedWord_compact a0 w hw)
  let M := maxJet m w
  have hM : 1≤M := one_le_maxJet m w
  have hM0 : 0≤M := by linarith
  refine ⟨C*M^w.length,(w.length:ℝ)*(C*M^w.length)*M,by positivity,by positivity,?_⟩
  filter_upwards [hBn] with n hn
  constructor
  · intro x hx
    exact mapped_bound hn hC hM0 (translateLetter (WithLp.toLp 2 x)) (fun _ => rfl)
      (fun a ha => ⟨translated_support_enlarged a0 w a ha x hx,
        (jet_translate_le m _ _).trans (jets_le_maxJet m w a ha).1⟩)
  · intro x hx y hy
    let δ := M*‖(WithLp.toLp 2 x : Paper.Space)-WithLp.toLp 2 y‖
    have h := map_telescope (hlin n) hn hC hM
      (show 0≤δ by dsimp [δ]; positivity)
      (translateLetter (WithLp.toLp 2 x)) (translateLetter (WithLp.toLp 2 y))
      (fun _ => rfl) (fun _ => rfl)
      w [] (by simp) (by simp [supported]) (by simp [bounded])
      (translated_telescope_input a0 m w x y hx hy)
    rw [dist_eq_norm]
    simp only [List.nil_append,List.length_map] at h
    unfold translatedCoeff pullback
    exact h.trans (by dsimp [δ]; ring_nf; rfl)

theorem translated_local_equi (a0 : ℝ) (Zn : ℕ → Coeff Letter)
    (hlin : ∀ n,ProfileLinear (Zn n)) (hB : LocalJetFamily Zn)
    (w : List Letter) (hw : compactWord w) (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0,∀ᶠ n in atTop,∀ x∈cell a0,∀ y∈cell a0,dist x y<δ →
      dist (translatedCoeff (Zn n) x w) (translatedCoeff (Zn n) y w)<ε := by
  obtain ⟨B,L,hB0,hL,h⟩ := translated_local_bounds a0 Zn hlin hB w hw
  have hcont : Continuous (WithLp.toLp 2 : Coordinates → Paper.Space) :=
    PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)
  have hu := Metric.uniformContinuousOn_iff.mp
    ((cell_compact a0).uniformContinuousOn_of_continuous hcont.continuousOn)
  obtain ⟨δ,hδ,hxy⟩ := hu (ε/(L+1)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h] with n hn
  intro x hx y hy hd
  have hh := hxy x hx y hy hd
  rw [dist_eq_norm] at hh
  calc
    _ ≤ L*‖(WithLp.toLp 2 x : Paper.Space)-WithLp.toLp 2 y‖ := hn.2 x hx y hy
    _ ≤ (L+1)*‖(WithLp.toLp 2 x : Paper.Space)-WithLp.toLp 2 y‖ := by gcongr; linarith
    _ < ε := by
      have he := (lt_div_iff₀ (by positivity : 0<L+1)).mp hh
      simpa [mul_comm] using he

theorem translated_local_bound (a0 : ℝ) (Zn : ℕ → Coeff Letter)
    (hlin : ∀ n,ProfileLinear (Zn n)) (hB : LocalJetFamily Zn)
    (w : List Letter) (hw : compactWord w) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ x∈cell a0,‖translatedCoeff (Zn n) x w‖≤B := by
  obtain ⟨B,L,hB0,hL,h⟩ := translated_local_bounds a0 Zn hlin hB w hw
  exact ⟨B,hB0,h.mono (fun n hn => hn.1)⟩

/-- No equicontinuity or translated norm-bound fields: only separately linear
old Z, the original coherent local jet estimate, and pointwise convergence of
actual shifted compact profiles. -/
structure CompactShiftedZLimit (a0 : ℝ) (Zn : ℕ → Coeff Letter) (Z : Coeff Letter) : Prop where
  linear : ∀ n,ProfileLinear (Zn n)
  jets : LocalJetFamily Zn
  point : ∀ w,compactWord w → ∀ x∈cell a0,Tendsto (fun n => translatedCoeff (Zn n) x w)
    atTop (𝓝 (translatedCoeff Z x w))

theorem CompactShiftedZLimit.equi {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : CompactShiftedZLimit a0 Zn Z) (w : List Letter) (hw : compactWord w)
    (ε : ℝ) (hε : 0<ε) :
    ∃ δ>0,∀ᶠ n in atTop,∀ x∈cell a0,∀ y∈cell a0,dist x y<δ →
      dist (translatedCoeff (Zn n) x w) (translatedCoeff (Zn n) y w)<ε :=
  translated_local_equi a0 Zn h.linear h.jets w hw ε hε

theorem CompactShiftedZLimit.bound {a0 : ℝ} {Zn : ℕ → Coeff Letter} {Z : Coeff Letter}
    (h : CompactShiftedZLimit a0 Zn Z) (w : List Letter) (hw : compactWord w) :
    ∃ B : ℝ,0≤B ∧ ∀ᶠ n in atTop,∀ x∈cell a0,‖translatedCoeff (Zn n) x w‖≤B :=
  translated_local_bound a0 Zn h.linear h.jets w hw

#print axioms enlargedWord_compact
#print axioms translated_support_enlarged
#print axioms jets_le_maxJet
#print axioms translated_telescope_input
#print axioms translated_local_bounds
#print axioms translated_local_equi
#print axioms translated_local_bound
#print axioms CompactShiftedZLimit.equi
#print axioms CompactShiftedZLimit.bound
end Step17Prep.Jet

import ChargeLimit.LaplaceGibbs

/-! The lowest action seen with strictly positive cutoff, even when the infimum lies on the cutoff boundary. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace

open Haar (Links law)
open Force (chord)
open TreeHaar (Free fill read)
variable {E : Type} [Fintype E] {N : ℕ+} {r R : ℝ} {F G : Links E}

variable {V : GaugeField N} {U : GaugeField (N*2)} {β : ℝ} {c : SU2 → ℝ}

variable {f g : Links (Free N) → ℝ} {k : ℕ}

def Available (c : SU2 → ℝ) (V : GaugeField N) :=
  ∃ F, 0 < prefactor c V F

def levels (c : SU2 → ℝ) (V : GaugeField N) :=
  action V '' {F | 0 < prefactor c V F}

def bottom (c : SU2 → ℝ) (V : GaugeField N) := sInf (levels c V)

lemma bdd (c : SU2 → ℝ) (V : GaugeField N) : BddBelow (levels c V) := by
  refine ⟨0,?_⟩
  rintro _ ⟨F,_,rfl⟩
  exact nonneg V F

lemma Available.nonempty (h : Available c V) : (levels c V).Nonempty := by
  obtain ⟨F,hF⟩ := h
  exact ⟨_,F,hF,rfl⟩

lemma le_action {F : Links (Free N)} (h : 0 < prefactor c V F) :
    bottom c V ≤ action V F :=
  csInf_le (bdd c V) ⟨F,h,rfl⟩

lemma Available.near (h : Available c V) {b : ℝ} (hb : bottom c V < b) :
    ∃ F, 0 < prefactor c V F ∧ action V F < b := by
  obtain ⟨_,⟨F,hF,rfl⟩,ht⟩ := exists_lt_of_csInf_lt h.nonempty hb
  exact ⟨F,hF,ht⟩

lemma Available.lower (h : Available c V) : Optimum.minimum V / 4 ≤ bottom c V := by
  refine le_csInf h.nonempty ?_
  rintro _ ⟨F,_,rfl⟩
  have he : Optimum.minimum V ≤ Tree.wilson (fill V F) :=
    (Optimum.minimize V).choose_spec.2 _ (TreeHaar.product V F)
  rw [Tree.wilson] at he
  unfold action
  linarith

lemma read_positive (hc : IsCutoff c) (he : fermionLinks U = V) (hp : 0 < wilsonWeight 0 c U) :
    0 < prefactor c V (read U) := by
  rw [prefactor,← he,TreeHaar.fill_read,Optimum.reduced_weight hc]
  exact hp

theorem available_iff (hc : IsCutoff c) (β : ℝ) (V : GaugeField N) :
    Available c V ↔ 0 < TreeHaar.density β c V := by
  rw [TreeHaar.exists_positive β hc]
  constructor
  · rintro ⟨F,hF⟩
    refine ⟨fill V F,TreeHaar.product V F,?_⟩
    rw [pointwise β hc]
    exact mul_pos (Real.exp_pos _) (mul_pos hF (Real.exp_pos _))
  rintro ⟨U,he,hp⟩
  refine ⟨read U,read_positive hc he ?_⟩
  rw [weight_eq β hc] at hp
  rw [weight_eq 0 hc]
  exact mul_pos (Real.exp_pos _) (pos_of_mul_pos_right hp (Real.exp_pos _).le)

lemma Available.partition_pos (h : Available c V) (hc : IsCutoff c) (β : ℝ) :
    0 < partition β c V := by
  have he := (available_iff hc β V).mp h
  rw [exact_density β hc] at he
  exact pos_of_mul_pos_right he (Real.exp_pos _).le

theorem attained (hc : IsCutoff c) (h : Optimum.Minimizes V U) (hp : 0 < wilsonWeight 0 c U) :
    bottom c V = Optimum.minimum V / 4 := by
  have ht := read_positive hc h.1 hp
  refine le_antisymm ((le_action ht).trans_eq ?_) (Available.lower ⟨_,ht⟩)
  rw [← h.value,action,← h.1,TreeHaar.fill_read,← Forest.reduce_wilson U,Tree.wilson]
  ring

end ChargeLimit.Laplace

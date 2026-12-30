import Paper.Wilson
namespace Paper
open Matrix Complex
noncomputable section
lemma raw_trace_inv_neg (g : SU2) (a : Fin 3) :
    trace (pauli a * g⁻¹.val) = - trace (pauli a * g.val) := by
  have hd : g.val.det = 1 := (mem_specialUnitaryGroup_iff.mp g.property).2
  have hq : g.val * (g⁻¹ : SU2).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
  have hA : g.val * adjugate g.val = 1 := by rw [mul_adjugate, hd, one_smul]
  have hv : (g⁻¹ : SU2).val = adjugate g.val := by
    calc
      (g⁻¹ : SU2).val = (g⁻¹ : SU2).val * 1 := by simp
      _ = (g⁻¹ : SU2).val * (g.val * adjugate g.val) := by rw [hA]
      _ = adjugate g.val := by
        rw [← mul_assoc, show (g⁻¹ : SU2).val * g.val = 1 from congrArg Subtype.val (inv_mul_cancel g), one_mul]
  rw [hv, adjugate_fin_two]
  fin_cases a <;> simp [pauli,trace_fin_two,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;> ring
lemma actual_strength_flip {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (ρ σ : Fin 4) (a : Fin 3) :
    fieldStrength U x σ ρ a = -fieldStrength U x ρ σ a := by
  rw [fieldStrength,fieldStrength,plaquette_flip,raw_trace_inv_neg,neg_div]
lemma actual_strength_field_flip {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (ρ σ α : Fin 4) :
    latticeField x U (.strength σ ρ α) = -latticeField x U (.strength ρ σ α) := by
  change (∑ a, fieldStrength U x σ ρ a • gluino (x,α,a)) = -(∑ a, fieldStrength U x ρ σ a • gluino (x,α,a))
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun a _ => by rw [actual_strength_flip,neg_smul]
lemma actual_strength_field_diagonal {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (ρ α : Fin 4) :
    latticeField x U (.strength ρ ρ α) = 0 := by
  have h := actual_strength_field_flip U x ρ ρ α
  have h2 : (2:ℂ) • latticeField x U (.strength ρ ρ α) = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact h
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
/-- A canonical coordinate (the 2 scalar and 24 increasing antisymmetric spinor slots). -/
def rawCanonical : Field → Field
  | .bilinear u => .bilinear u
  | .strength ρ σ α => if ρ ≤ σ then .strength ρ σ α else .strength σ ρ α

def rawSign : Field → ℂ
  | .bilinear _ => 1
  | .strength ρ σ _ => if ρ < σ then 1 else if ρ = σ then 0 else -1

lemma actual_field_canonical {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (l : Field) :
    latticeField x U l = rawSign l • latticeField x U (rawCanonical l) := by
  cases l with
  | bilinear u => simp [rawSign, rawCanonical]
  | strength ρ σ α =>
    rcases lt_trichotomy ρ σ with h|h|h
    · simp [rawSign, rawCanonical, h, h.le]
    · subst σ
      simp [rawSign, rawCanonical, actual_strength_field_diagonal]
    · simp only [rawSign, rawCanonical, not_lt.mpr h.le, if_false, ne_of_gt h, not_le.mpr h, neg_smul, one_smul]
      rw [actual_strength_field_flip U x σ ρ α]
def rawReduce : Matrix Field Field ℂ :=
  fun l m => if m = rawCanonical l then rawSign l else 0
lemma actual_field_reduce {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (l : Field) :
    latticeField x U l = ∑ m, rawReduce l m • latticeField x U m := by
  rw [actual_field_canonical U x l]
  symm
  simp [rawReduce, ite_smul]
lemma actual_row_reduce {N : ℕ+} (U : GaugeField (N*2)) (x : Lattice N) (Z : Matrix Field Field ℂ) (l : Field) :
    (∑ m, Z l m • latticeField x U m) = ∑ j, (Z * rawReduce) l j • latticeField x U j := by
  calc
    _ = ∑ m, Z l m • (∑ j, rawReduce m j • latticeField x U j) := by
      exact Finset.sum_congr rfl fun m _ => congrArg (fun y => Z l m • y) (actual_field_reduce U x m)
    _ = _ := by
      simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
lemma actual_correlation_reduce {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f =
      latticeCorrelation (N:=N) a β c (Z * rawReduce) l f := by
  unfold latticeCorrelation
  exact Finset.sum_congr rfl fun x _ => congrArg (fun y => (a:ℂ)^(4*k) * f (fun j => position a (x j)) * expectation β c y) (by
    funext U
    exact congrArg (fun L : List (Grassmann N) => L.prod) (congrArg List.ofFn (funext fun j => actual_row_reduce U (x j) Z (l j))))
#print axioms actual_correlation_reduce
/-- Only these 26 raw source slots can remain after reduction. -/
def rawIndependent : Field → Prop
  | .bilinear _ => True
  | .strength ρ σ _ => ρ < σ
lemma rawReduce_supported (l m : Field) (h : ¬ rawIndependent m) : rawReduce l m = 0 := by
  by_cases hm : m = rawCanonical l
  · subst m
    simp only [rawReduce, if_true]
    cases l with
    | bilinear u => simp [rawCanonical, rawIndependent] at h
    | strength ρ σ α =>
      rcases lt_trichotomy ρ σ with e|e|e
      · simp [rawCanonical, rawIndependent, e, e.le] at h
      · subst σ; simp [rawSign]
      · simp [rawCanonical, rawIndependent, e, not_le.mpr e] at h
  · simp [rawReduce,hm]
lemma rawReduce_parity (l m : Field) (h : ¬ (l.fermionic ↔ m.fermionic)) : rawReduce l m = 0 := by
  by_cases hm : m = rawCanonical l
  · subst m
    cases l with
    | bilinear u => simp [rawCanonical, Field.fermionic] at h
    | strength ρ σ α => 
      by_cases e : ρ ≤ σ <;> simp [rawCanonical, Field.fermionic, e] at h
  · simp [rawReduce,hm]
#print axioms actual_field_reduce
#print axioms rawReduce_supported
lemma actual_Z_reduced_support (Z : Matrix Field Field ℂ) (l m : Field) (h : ¬ rawIndependent m) :
    (Z * rawReduce) l m = 0 := by
  simp [Matrix.mul_apply,rawReduce_supported _ _ h]
lemma actual_Z_reduced_parity (Z : Matrix Field Field ℂ)
    (hZ : ∀ l m, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) (l m : Field)
    (h : ¬ (l.fermionic ↔ m.fermionic)) : (Z * rawReduce) l m = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hlj : l.fermionic ↔ j.fermionic
  · rw [rawReduce_parity j m (fun hjm => h (hlj.trans hjm)),mul_zero]
  · rw [hZ l j hlj,zero_mul]
instance rawIndependentDecision : DecidablePred rawIndependent := fun l =>
  match l with
  | .bilinear _ => isTrue trivial
  | .strength ρ σ _ => inferInstanceAs (Decidable (ρ < σ))

lemma actual_rawIndependent_card : Fintype.card { l : Field // rawIndependent l } = 26 := by
  decide
/-- One actual cutoff roster may enumerate differing source orders and tests. It does not assume any limit.
Uniform per-roster complex bounds are the analytic input to the compact selection. -/
theorem actual_countable_cutoff_subsequence
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (k : ℕ → ℕ) (l : ∀ j, Fin (k j) → Field) (f : ∀ j, (Fin (k j) → Space) → ℂ)
    (M : ℕ → ℝ)
    (hM : ∀ n j, ‖latticeCorrelation (N:=N n) (a n) (β n) c (Z n) (l j) (f j)‖ ≤ M j) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℂ), StrictMono φ ∧
      ∀ j, Filter.Tendsto (fun n => latticeCorrelation (N:=N (φ n)) (a (φ n)) (β (φ n)) c
        (Z (φ n) * rawReduce) (l j) (f j)) Filter.atTop (nhds (L j)) := by
  let X : ℕ → ℕ → ℂ := fun n j => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) (l j) (f j)
  let S : Set (ℕ → ℂ) := {v | ∀ j, v j ∈ Metric.closedBall (0:ℂ) (M j)}
  have hs : IsCompact S := isCompact_pi_infinite (fun j => isCompact_closedBall _ _)
  have hXS : ∀ n, X n ∈ S := by
    intro n j
    simpa [X, Metric.mem_closedBall, dist_zero_right] using hM n j
  obtain ⟨L, _, φ, hφ, hL⟩ := hs.isSeqCompact hXS
  refine ⟨φ,L,hφ,fun j => ?_⟩
  have hj := tendsto_pi_nhds.mp hL j
  exact hj.congr fun n => actual_correlation_reduce (a (φ n)) (β (φ n)) c (Z (φ n)) (l j) (f j)
open Filter
open scoped SchwartzMap

/-- Exactly the dependent TimeOrdered test roster in the author target. -/
structure OrderedCutoffTest where
  k : ℕ
  l : Fin k → Field
  f : 𝓢(Fin k → Space, ℂ)
  ordered : TimeOrdered f

def cutoffTestValue (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    (q : OrderedCutoffTest) : ℂ :=
  latticeCorrelation (N:=N) a β c Z q.l q.f

/-- The common countable extraction extends to EVERY actual TimeOrdered Schwartz
test from uniform equicontinuity on a dense labelled roster. The radius function
is supplied by the actual uniform fixed-type seminorm estimate; it need not
compare different source orders, only the chosen approximation labels.
This does not assume convergence on the full space. -/
theorem actual_all_ordered_cutoff_subsequence
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ) (Z : ℕ → Matrix Field Field ℂ)
    (r : ℕ → OrderedCutoffTest) (M : ℕ → ℝ)
    (rad : OrderedCutoffTest → ℕ → ℝ) (agrees : OrderedCutoffTest → ℕ → Prop)
    (hM : ∀ n j, ‖cutoffTestValue (N n) (a n) (β n) c (Z n) (r j)‖ ≤ M j)
    (heq : ∀ q j, agrees q j → ∀ n,
      dist (cutoffTestValue (N n) (a n) (β n) c (Z n) q)
        (cutoffTestValue (N n) (a n) (β n) c (Z n) (r j)) ≤ rad q j)
    (hdense : ∀ q ε, 0 < ε → ∃ j, agrees q j ∧ rad q j < ε) :
    ∃ (φ : ℕ → ℕ) (L : OrderedCutoffTest → ℂ), StrictMono φ ∧
      ∀ q, Tendsto (fun n => cutoffTestValue (N (φ n)) (a (φ n)) (β (φ n)) c
        (Z (φ n) * rawReduce) q) atTop (nhds (L q)) := by
  obtain ⟨φ, L0, hφ, h0⟩ := actual_countable_cutoff_subsequence N a β c Z
    (fun j => (r j).k) (fun j => (r j).l) (fun j => (r j).f) M hM
  let X : OrderedCutoffTest → ℕ → ℂ := fun q n =>
    cutoffTestValue (N (φ n)) (a (φ n)) (β (φ n)) c (Z (φ n)) q
  have hX (j : ℕ) : Tendsto (X (r j)) atTop (nhds (L0 j)) := by
    apply (h0 j).congr
    intro n
    exact (actual_correlation_reduce (a (φ n)) (β (φ n)) c (Z (φ n)) (r j).l (r j).f).symm
  have hC (q : OrderedCutoffTest) : CauchySeq (X q) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨j,hj,hR⟩ := hdense q (ε/3) (by positivity)
    obtain ⟨m0,hm0⟩ := Metric.cauchySeq_iff.mp (hX j).cauchySeq (ε/3) (by positivity)
    refine ⟨m0, fun m hm n hn => ?_⟩
    have hmj := heq q j hj (φ m)
    have hnj := heq q j hj (φ n)
    change dist (X q m) (X (r j) m) ≤ rad q j at hmj
    change dist (X q n) (X (r j) n) ≤ rad q j at hnj
    calc
      dist (X q m) (X q n) ≤ dist (X q m) (X (r j) m) + dist (X (r j) m) (X q n) := dist_triangle _ _ _
      _ ≤ dist (X q m) (X (r j) m) + (dist (X (r j) m) (X (r j) n) + dist (X (r j) n) (X q n)) :=
        add_le_add (le_refl _) (dist_triangle _ _ _)
      _ < ε := by
        rw [dist_comm (X (r j) n) (X q n)]
        linarith [hm0 m hm n hn]
  choose L hL using fun q => cauchySeq_tendsto_of_complete (hC q)
  refine ⟨φ,L,hφ,fun q => (hL q).congr ?_⟩
  intro n
  exact actual_correlation_reduce (a (φ n)) (β (φ n)) c (Z (φ n)) q.l q.f
/-- Literal finite word coefficient including the common author normalized source. -/
def actualWordCoefficient {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (x : Fin k → Lattice N) : ℂ :=
  (a:ℂ)^(4*k) * expectation β c
    (fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)

/-- A *fixed compact* ordered support pays only its own physical tuples.
No absolute coefficient outside this set is needed. -/
def actualSupportMass {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (R : Finset (Fin k → Lattice N)) : ℝ :=
  ∑ x ∈ R, ‖actualWordCoefficient a β c Z l x‖

lemma latticeCorrelation_actual_support_sum {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ))
    (R : Finset (Fin k → Lattice N))
    (hR : ∀ x : Fin k → Lattice N, x ∉ R → f (fun j => position a (x j)) = 0) :
    latticeCorrelation (N:=N) a β c Z l f =
      ∑ x ∈ R, actualWordCoefficient a β c Z l x * f (fun j => position a (x j)) := by
  classical
  unfold latticeCorrelation
  calc
    _ = ∑ x : Fin k → Lattice N, actualWordCoefficient a β c Z l x * f (fun j => position a (x j)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold actualWordCoefficient
      ring
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [hR x hx, mul_zero]

lemma latticeCorrelation_actual_support_bound {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : 𝓢(Fin k → Space, ℂ))
    (R : Finset (Fin k → Lattice N))
    (hR : ∀ x : Fin k → Lattice N, x ∉ R → f (fun j => position a (x j)) = 0) :
    ‖latticeCorrelation (N:=N) a β c Z l f‖ ≤
      actualSupportMass a β c Z l R * SchwartzMap.seminorm ℂ 0 0 f := by
  rw [latticeCorrelation_actual_support_sum a β c Z l f R hR]
  unfold actualSupportMass
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f _) (norm_nonneg _)

lemma latticeCorrelation_test_sub {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f g : 𝓢(Fin k → Space, ℂ)) :
    latticeCorrelation (N:=N) a β c Z l f - latticeCorrelation (N:=N) a β c Z l g =
      latticeCorrelation (N:=N) a β c Z l (f-g : 𝓢(Fin k → Space, ℂ)) := by
  unfold latticeCorrelation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  change _ = (a:ℂ)^(4*k) * (f (fun j => position a (x j)) - g (fun j => position a (x j))) *
    expectation β c _
  ring

lemma latticeCorrelation_test_dist_support {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f g : 𝓢(Fin k → Space, ℂ))
    (R : Finset (Fin k → Lattice N))
    (hR : ∀ x : Fin k → Lattice N, x ∉ R → f (fun j => position a (x j)) = 0 ∧
      g (fun j => position a (x j)) = 0) :
    dist (latticeCorrelation (N:=N) a β c Z l f) (latticeCorrelation (N:=N) a β c Z l g) ≤
      actualSupportMass a β c Z l R * SchwartzMap.seminorm ℂ 0 0 (f-g) := by
  rw [dist_eq_norm, latticeCorrelation_test_sub]
  apply latticeCorrelation_actual_support_bound a β c Z l (f-g) R
  intro x hx
  change f (fun j => position a (x j)) - g (fun j => position a (x j)) = 0
  rw [(hR x hx).1, (hR x hx).2, sub_zero]
lemma actualSupportMass_pointwise {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (R : Finset (Fin k → Lattice N)) (B : ℝ)
    (hB : ∀ x ∈ R, ‖expectation β c
      (fun U => (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod)‖ ≤ B) :
    actualSupportMass a β c Z l R ≤ |a|^(4*k) * (R.card:ℝ) * B := by
  unfold actualSupportMass actualWordCoefficient
  calc
    _ ≤ ∑ x ∈ R, |a|^(4*k) * B := by
      apply Finset.sum_le_sum
      intro x hx
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB x hx) (pow_nonneg (abs_nonneg a) _)
    _ = _ := by simp; ring
/-- Exact finite count in the true centered integer-coordinate chart. -/
lemma actual_tuple_box_count {N : ℕ+} {k : ℕ} (R : Finset (Fin k → Lattice N)) (m : ℕ)
    (hR : ∀ x ∈ R, ∀ j i, -(m:ℤ) ≤ (x j i).valMinAbs ∧ (x j i).valMinAbs ≤ (m:ℤ)) :
    R.card ≤ (2*m+1)^(4*k) := by
  classical
  let A := Finset.Icc (-(m:ℤ)) (m:ℤ)
  let f : {x // x ∈ R} → (Fin k → Fin 4 → {z // z ∈ A}) :=
    fun x j i => ⟨(x.val j i).valMinAbs, Finset.mem_Icc.mpr (hR x.val x.property j i)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    funext j i
    apply ZMod.injective_valMinAbs
    exact congrArg Subtype.val (congrFun (congrFun h j) i)
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
  have hA : A.card = 2*m+1 := by
    unfold A
    rw [Int.card_Icc]
    omega
  rw [hA, ← pow_mul] at hc
  exact hc
lemma actual_position_box_volume {N : ℕ+} {k : ℕ} (R : Finset (Fin k → Lattice N)) (a M : ℝ)
    (ha : 0 < a) (hM : 0 ≤ M)
    (hR : ∀ x ∈ R, ∀ j i, |position a (x j) i| ≤ M) :
    a^(4*k) * (R.card:ℝ) ≤ (2*M+3*a)^(4*k) := by
  let m := ⌈M/a⌉₊
  have hm : M/a ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < M/a + 1 := Nat.ceil_lt_add_one (div_nonneg hM ha.le)
  have hbox : ∀ x ∈ R, ∀ j i, -(m:ℤ) ≤ (x j i).valMinAbs ∧ (x j i).valMinAbs ≤ (m:ℤ) := by
    intro x hx j i
    have h := hR x hx j i
    change |a * ((x j i).valMinAbs : ℝ)| ≤ M at h
    rw [abs_mul, abs_of_pos ha] at h
    have h' : |((x j i).valMinAbs : ℝ)| ≤ M/a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using h)
    have hb := abs_le.mp (h'.trans hm)
    exact ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hc : (R.card:ℝ) ≤ (2*(m:ℝ)+1)^(4*k) := by
    exact_mod_cast actual_tuple_box_count R m hbox
  have hmA : a * (m:ℝ) ≤ M+a := by
    have hh := mul_le_mul_of_nonneg_left hm'.le ha.le
    rw [mul_add, mul_comm a (M/a), div_mul_cancel₀ _ ha.ne',mul_one] at hh
    exact hh
  calc
    _ ≤ a^(4*k) * (2*(m:ℝ)+1)^(4*k) := mul_le_mul_of_nonneg_left hc (pow_nonneg ha.le _)
    _ = (a*(2*(m:ℝ)+1))^(4*k) := by rw [mul_pow]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      linarith only [hmA]
/-- The actual marked smeared source estimate is naturally a finite continuous
Schwartz seminorm. No microscopic pointwise absolute mass is assumed here. -/
lemma latticeCorrelation_test_dist_seminorm {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (p : Seminorm ℂ 𝓢(Fin k → Space,ℂ))
    (f g : 𝓢(Fin k → Space, ℂ))
    (hp : ‖latticeCorrelation (N:=N) a β c Z l (f-g : 𝓢(Fin k → Space,ℂ))‖ ≤ p (f-g)) :
    dist (latticeCorrelation (N:=N) a β c Z l f) (latticeCorrelation (N:=N) a β c Z l g) ≤ p (f-g) := by
  rw [dist_eq_norm,latticeCorrelation_test_sub]
  exact hp
/-- A genuine retained finite birth carries finite coefficient rows and their
actual sampling sites; its exact comparison to the microscopic source is the
analytic marked-difference input, not an assumed limit. -/
theorem actual_finite_reference_seminorm {N : ℕ+} {J : Type*} [Fintype J]
    (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (w : J → ℂ) (y : J → (Fin k → Space))
    (p : Seminorm ℂ 𝓢(Fin k → Space, ℂ)) (C : ℝ)
    (f : 𝓢(Fin k → Space, ℂ))
    (hComparison : ‖latticeCorrelation (N:=N) a β c Z l f - ∑ j, w j * f (y j)‖ ≤ C * p f) :
    ‖latticeCorrelation (N:=N) a β c Z l f‖ ≤
      C * p f + (∑ j, ‖w j‖) * SchwartzMap.seminorm ℂ 0 0 f := by
  let b : ℂ := ∑ j, w j * f (y j)
  let z := latticeCorrelation (N:=N) a β c Z l f
  have hB : ‖b‖ ≤ (∑ j, ‖w j‖) * SchwartzMap.seminorm ℂ 0 0 f := by
    unfold b
    apply (norm_sum_le _ _).trans
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ f _) (norm_nonneg _)
  change ‖z‖ ≤ _
  have hTriangle : ‖z‖ ≤ ‖z-b‖ + ‖b‖ := by
    calc
      ‖z‖ = ‖z-b+b‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le (z-b) b
  exact hTriangle.trans (add_le_add hComparison hB)
#print axioms actual_finite_reference_seminorm
#print axioms latticeCorrelation_test_dist_seminorm
#print axioms actual_position_box_volume
#print axioms actual_tuple_box_count
#print axioms actualSupportMass_pointwise
#print axioms latticeCorrelation_actual_support_sum
#print axioms latticeCorrelation_actual_support_bound
#print axioms latticeCorrelation_test_sub
#print axioms latticeCorrelation_test_dist_support
#print axioms actual_all_ordered_cutoff_subsequence
#print axioms actual_countable_cutoff_subsequence
#print axioms actual_rawIndependent_card
#print axioms actual_Z_reduced_support
#print axioms actual_Z_reduced_parity
#print axioms rawReduce_parity
#print axioms actual_strength_field_flip
#print axioms actual_strength_field_diagonal
end
end Paper

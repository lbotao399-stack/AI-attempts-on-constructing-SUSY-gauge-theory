Strict PASS exact actual author direct source Step18 limit receiver. Current author27e9295f Target blob967fa99dc901bf0d66349b641fde1156cf62364c, exact compiled author-39a-proof. Source t06-uv20/donor/Step18ReflectionLimit.lean SHA87de5b973d493bce3e8b6d382f7cc3dc40259d9609602057747a3b7e49dd8e7f; olean7234dfd91b0cb65b177ca5d1dde5a6a67ff7ada3142883a2af3b7223e700bca8, log4b0a40f3e588053ccce1905fad6ee6ed23a5307238d0e06991bb37cd7567e39b. Exact pinned Lean4.32.0 commit8c9756b28, one thread, --trust=0 -DwarningAsError=true -DmaxHeartbeats=1000000, timeout180; EXIT0. Axiom reports exactly standard [propext, Classical.choice, Quot.sound] for reflectedGramEval_tendsto, reflectedGramPositive_limit, reflectedGramPositive_from_auxiliary, literalGramRead_tendsto, continuumGramRead_tendsto, actual_literal_reflection_two_limits.

The actual author latticeCorrelation (direct doubled N*2 gauge law, centered labels, literal fine plaquette) is used in LiteralGramTerm and literalGramRead, with actual finite numerical coefficients, TimeOrdered profile proof, arbitrary finite term list per entry. Given actual entrywise normalized auxiliary comparison tending to zero and true auxiliary complex PSD, exact positivity persists at each fixed retained period first, then infinite-volume limit. Both real nonnegativity and zero imaginary part, all finite complex test coefficients, are tracked. This is the exact native limit receiver for D01's independently accepted physical same-law two-fit written comparison; it does NOT prove that comparison or assert microscopic physical RP, all-axis supplier, reconstruction or full Step18/T score.

Exact source:
```lean
import Paper.Target

namespace Paper
open Matrix Complex Filter
open scoped Topology SchwartzMap
noncomputable section
set_option simprocs false

/-- Exact quadratic reflected Gram reading, including sesquilinear
coefficients in the whole finite family, not just each diagonal. -/
def reflectedGramEval {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (v : Fin m → ℂ) : ℂ :=
  ∑ i, ∑ j, star (v i) * G i j * v j

def ReflectedGramPositive {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ v, 0 ≤ (reflectedGramEval G v).re ∧ (reflectedGramEval G v).im = 0

theorem reflectedGramEval_tendsto {m : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (H i j))) (v : Fin m → ℂ) :
    Tendsto (fun n => reflectedGramEval (G n) v) atTop (𝓝 (reflectedGramEval H v)) := by
  unfold reflectedGramEval
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (tendsto_const_nhds.mul (h i j)).mul tendsto_const_nhds

/-- Entrywise limits of actual reflected positive matrices remain
positive as complex Gram matrices. Both real nonnegativity and zero
imaginary part are retained. -/
theorem reflectedGramPositive_limit {m : ℕ}
    (G : ℕ → Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (H i j)))
    (p : ∀ n, ReflectedGramPositive (G n)) : ReflectedGramPositive H := by
  intro v
  have ht := reflectedGramEval_tendsto G H h v
  have hr := (continuous_re.tendsto _).comp ht
  have hi := (continuous_im.tendsto _).comp ht
  refine ⟨ge_of_tendsto hr (Eventually.of_forall fun n => (p n v).1),?_⟩
  have hz : Tendsto (fun n => (reflectedGramEval (G n) v).im) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n => (p n v).2.symm)
  exact tendsto_nhds_unique hi hz

/-- A normalized auxiliary heat/positive-source Gram comparison with
entrywise error tending to zero is sufficient. No finite-cutoff RP
for the projected physical Pfaffian is asserted. -/
theorem reflectedGramPositive_from_auxiliary {m : ℕ}
    (G A : ℕ → Matrix (Fin m) (Fin m) ℂ) (H : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i j, Tendsto (fun n => G n i j) atTop (𝓝 (H i j)))
    (e : ∀ i j, Tendsto (fun n => G n i j - A n i j) atTop (𝓝 0))
    (p : ∀ n, ReflectedGramPositive (A n)) : ReflectedGramPositive H := by
  apply reflectedGramPositive_limit A H _ p
  intro i j
  simpa only [sub_sub_cancel,sub_zero] using (h i j).sub (e i j)

/-- One genuine finite literal lattice marked source term. Different
terms may have different word lengths; the finite Gram entry is a
sum of these terms, including reflection phases and source rows. -/
structure LiteralGramTerm where
  k : ℕ
  labels : Fin k → Field
  profile : 𝓢(Fin k → Space,ℂ)
  coefficient : ℂ
  ordered : TimeOrdered profile

/-- Actual author literal latticeCorrelation, with the actual doubled
gauge lattice and centered field dictionary through that definition. -/
def literalGramRead (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ)
    (Z : Matrix Field Field ℂ) (terms : List LiteralGramTerm) : ℂ :=
  (terms.map fun t => t.coefficient *
      latticeCorrelation (N:=N) a β c Z t.labels t.profile).sum

def continuumGramRead (F : LiteralGramTerm → ℂ) (terms : List LiteralGramTerm) : ℂ :=
  (terms.map fun t => t.coefficient * F t).sum

/-- Any finite number of actual target source readings can be passed
to the same cutoff limit, including all terms of a reflected word
family and its numerical source coefficients. -/
theorem literalGramRead_tendsto (N : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (terms : List LiteralGramTerm)
    (F : LiteralGramTerm → ℂ)
    (h : ∀ t ∈ terms, Tendsto
      (fun n => latticeCorrelation (N:=N n) (a n) (β n) c (Z n) t.labels t.profile)
      atTop (𝓝 (F t))) :
    Tendsto (fun n => literalGramRead (N n) (a n) (β n) c (Z n) terms)
      atTop (𝓝 (continuumGramRead F terms)) := by
  induction terms with
  | nil => simp [literalGramRead,continuumGramRead]
  | cons t ts ih =>
    have ht := (tendsto_const_nhds (x := t.coefficient)).mul (h t (List.mem_cons_self))
    have p := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ht.add p

theorem continuumGramRead_tendsto (terms : List LiteralGramTerm)
    (F : ℕ → LiteralGramTerm → ℂ) (H : LiteralGramTerm → ℂ)
    (h : ∀ t ∈ terms, Tendsto (fun n => F n t) atTop (𝓝 (H t))) :
    Tendsto (fun n => continuumGramRead (F n) terms) atTop (𝓝 (continuumGramRead H terms)) := by
  induction terms with
  | nil => simp [continuumGramRead]
  | cons t ts ih =>
    have ht := (tendsto_const_nhds (x := t.coefficient)).mul (h t (List.mem_cons_self))
    have p := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    exact ht.add p

/-- Direct exact author source receiver for Step18: actual finite
reflected source family, cutoff-first at each fixed period, then
infinite period. The auxiliary Gram comparison is the actual positive
heat/source input still required; no sector or RP existence assumed
as final conclusion. -/
theorem actual_literal_reflection_two_limits {m : ℕ}
    (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (c : SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (terms : Fin m → Fin m → List LiteralGramTerm)
    (F : ℕ → LiteralGramTerm → ℂ) (Ffinal : LiteralGramTerm → ℂ)
    (A : ℕ → ℕ → Matrix (Fin m) (Fin m) ℂ)
    (cut : ∀ p i j t, t ∈ terms i j → Tendsto
      (fun n => latticeCorrelation (N:=N p n) (a p n) (β p n) c (Z p n) t.labels t.profile)
      atTop (𝓝 (F p t)))
    (err : ∀ p i j, Tendsto
      (fun n => literalGramRead (N p n) (a p n) (β p n) c (Z p n) (terms i j) - A p n i j)
      atTop (𝓝 0))
    (aux : ∀ p n, ReflectedGramPositive (A p n))
    (vol : ∀ i j t, t ∈ terms i j → Tendsto (fun p => F p t) atTop (𝓝 (Ffinal t))) :
    (∀ p, ReflectedGramPositive (fun i j => continuumGramRead (F p) (terms i j))) ∧
    ReflectedGramPositive (fun i j => continuumGramRead Ffinal (terms i j)) := by
  have hfixed (p : ℕ) :
      ReflectedGramPositive (fun i j => continuumGramRead (F p) (terms i j)) := by
    apply reflectedGramPositive_from_auxiliary
      (fun n i j => literalGramRead (N p n) (a p n) (β p n) c (Z p n) (terms i j)) (A p)
    · intro i j
      exact literalGramRead_tendsto (N p) (a p) (β p) c (Z p) (terms i j) (F p) (cut p i j)
    · exact err p
    · exact aux p
  refine ⟨hfixed,?_⟩
  apply reflectedGramPositive_limit (fun p i j => continuumGramRead (F p) (terms i j)) _
  · intro i j
    exact continuumGramRead_tendsto (terms i j) F Ffinal (vol i j)
  · exact hfixed

end
end Paper
#print axioms Paper.reflectedGramEval_tendsto
#print axioms Paper.reflectedGramPositive_limit
#print axioms Paper.reflectedGramPositive_from_auxiliary
#print axioms Paper.literalGramRead_tendsto
#print axioms Paper.actual_literal_reflection_two_limits
#print axioms Paper.continuumGramRead_tendsto

```
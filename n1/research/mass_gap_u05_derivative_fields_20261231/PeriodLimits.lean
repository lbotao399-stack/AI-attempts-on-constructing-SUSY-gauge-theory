import DerivativeFields.Interpolation
import DerivativeFields.Determinants

/-! # Determinants at independently varying periods -/

noncomputable section
namespace DerivativeFields
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function MeasureTheory GoT LatticeGap
open LatticeDag LatticeDag.FieldNodes LatticeDag.Ordered LatticeDag.OneMap
variable {tr : Trajectory} {R : Renormalization tr} {k n : ℕ} {μ : Fin 4}
variable {G : Points} {o : Ops} {V : Label}
open LatticeGap.Xi LatticeDag.Xi Matrix Module
variable {I : Type} {Z : I → ℕ → ℕ → Fin k → ℂ} {v : I → ℕ → Fin k → ℂ}
variable {c : Fin k → ℂ}

/-! Outer clusters of the period limits, without selecting a common infinite-volume state. -/

/-- Each row eventually lies in its own compact set at the outer limit.
No convergence in the period index is imposed here. -/
structure Boxed (Z : I → ℕ → ℕ → Fin k → ℂ) (v : I → ℕ → Fin k → ℂ) : Prop where
  inner : ∀ p, ∀ᶠ i in atTop, Tendsto (Z p i) atTop (𝓝 (v p i))
  compact : ∀ p, ∃ K, IsCompact K ∧ ∀ᶠ i in atTop, v p i ∈ K

theorem cluster_test {X : Type} [TopologicalSpace X] [FirstCountableTopology X]
    {a : ℕ → X} {K : Set X} (hk : IsCompact K) (ha : ∀ᶠ i in atTop, a i ∈ K)
    {f : X → ℂ} (hc : Continuous f)
    (hz : ∀ b, ∀ l : ℕ → ℕ, StrictMono l → Tendsto (a ∘ l) atTop (𝓝 b) → f b = 0) :
    Tendsto (f ∘ a) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  by_contra h
  have m : ∃ᶠ i in atTop, a i ∈ K ∩ {x | ε ≤ dist (f x) 0} := by
    have m' : ∃ᶠ i in atTop, ¬ dist ((f ∘ a) i) 0 < ε := not_eventually.mp h
    exact (m'.and_eventually ha).mono fun i hi => ⟨hi.2, not_lt.mp hi.1⟩
  obtain ⟨b,hb,l,hl,t⟩ := (hk.inter_right
    (isClosed_le continuous_const (hc.dist continuous_const))).tendsto_subseq' m
  have e : ε ≤ dist (f b) 0 := hb.2
  rw [hz b l hl t, dist_self] at e
  exact (not_le.mpr he) e

theorem iter_iff {F : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (h : ∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 (g i))) :
    IterLim F 0 ↔ Tendsto g atTop (𝓝 0) := by
  constructor
  · rintro ⟨a, ha, t⟩
    apply t.congr'
    filter_upwards [ha, h] with i e f
    exact tendsto_nhds_unique e f
  exact fun t => ⟨g, h, t⟩

theorem tiny_of_inner {F : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (h : ∀ᶠ i in atTop, Tendsto (F i) atTop (𝓝 (g i))) (t : Tendsto g atTop (𝓝 0)) :
    Tiny F := by
  simpa only [sub_zero] using tiny_of_iterLim ((iter_iff h).mpr t)

/-! Every independently accessible limiting row tests the same coefficient vector. -/

structure Cluster (v : I → ℕ → Fin k → ℂ) where
  p : I
  l : ℕ → ℕ
  mono : StrictMono l
  row : Fin k → ℂ
  lim : Tendsto (v p ∘ l) atTop (𝓝 row)

theorem dot_continuous (c : Fin k → ℂ) : Continuous (fun x => x ⬝ᵥ c) := by
  simp only [dotProduct]
  exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const

theorem cluster_iff (h : Boxed Z v) (c : Fin k → ℂ) :
    (∀ p, IterLim (fun i N => Z p i N ⬝ᵥ c) 0) ↔
      ∀ a : Cluster v, a.row ⬝ᵥ c = 0 := by
  have e (p : I) : IterLim (fun i N => Z p i N ⬝ᵥ c) 0 ↔
      Tendsto (fun i => v p i ⬝ᵥ c) atTop (𝓝 0) := by
    apply iter_iff
    filter_upwards [h.inner p] with i hi
    exact ((dot_continuous c).tendsto _).comp hi
  simp_rw [e]
  constructor
  · intro z a
    exact tendsto_nhds_unique (((dot_continuous c).tendsto _).comp a.lim)
      ((z a.p).comp a.mono.tendsto_atTop)
  intro a p
  obtain ⟨K,hk,hp⟩ := h.compact p
  exact cluster_test hk hp (dot_continuous c)
    fun b l hl t => a ⟨p,l,hl,b,t⟩

theorem tiny_cluster {l : ℕ → ℕ} (h : Boxed Z v) (p : I) (hl : StrictMono l)
    {y : Fin k → ℂ} (t : Tendsto (v p ∘ l) atTop (𝓝 y)) (j : Fin k) :
    Tiny fun i N => Z p (l i) N j - y j := by
  apply tiny_of_iterLim
  refine ⟨fun i => v p (l i) j, ?_, (tendsto_pi_nhds.mp t) j⟩
  filter_upwards [hl.tendsto_atTop.eventually (h.inner p)] with i hi
  exact (tendsto_pi_nhds.mp hi) j

/-! Rank loss by one row, with no condition on the size of the row set. -/

def annihilator (x : Fin k → ℂ) : Dual ℂ (Fin k → ℂ) where
  toFun c := x ⬝ᵥ c
  map_add' := dotProduct_add x
  map_smul' := fun z y => by
    change x ⬝ᵥ z • y = z • (x ⬝ᵥ y)
    rw [dotProduct_smul]

theorem singular_iff (R : I → Fin k → ℂ) :
    (∀ p : Fin k → I, (of fun j l => R (p j) l).det = 0) ↔
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ p, R p ⬝ᵥ c = 0 := by
  constructor
  · intro h
    by_contra hn
    have sep : ∀ c : Fin k → ℂ, (∀ p, (annihilator ∘ R) p c = 0) → c = 0 :=
      fun c hc => by_contra fun he => hn ⟨c,he,hc⟩
    have f := sampling (annihilator ∘ R) sep
    rw [finrank_pi, Fintype.card_fin] at f
    obtain ⟨p,-,hp,-⟩ := f
    let M := of fun j l => R (p j) l
    have u := Matrix.mulVec_injective_iff_isUnit.mp (show Injective M.mulVec from hp)
    exact (isUnit_iff_ne_zero.mp ((M.isUnit_iff_isUnit_det).mp u)) (h p)
  rintro ⟨c, hc, e⟩ p
  by_contra hn
  let M := of fun j l => R (p j) l
  have h : Injective M.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  have z : M *ᵥ c = 0 := funext fun j => e (p j)
  exact hc (h (z.trans (Matrix.mulVec_zero M).symm))

/-! Independent thinning of the period variable in each row. -/

def sampleMatrix (Z : I → ℕ → ℕ → Fin k → ℂ) (u : Fin k → I)
    (l : Fin k → ℕ → ℕ) (i N : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  of fun j a => Z (u j) (l j i) N a

/-- A common cutoff N at each fixed tuple of periods. Probes may repeat.
The period index sequences may be different even for two copies of one probe. -/
def Thin (Z : I → ℕ → ℕ → Fin k → ℂ) : Prop :=
  ∀ u l, (∀ j, StrictMono (l j)) → Tiny fun i N => (sampleMatrix Z u l i N).det

theorem Thin.relation (h : Boxed Z v) (z : Thin Z) :
    ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ p, IterLim (fun i N => Z p i N ⬝ᵥ c) 0 := by
  simp_rw [cluster_iff h]
  apply (singular_iff (Cluster.row (v := v))).mp
  intro a
  exact (det_zero_iff (F := sampleMatrix Z (fun j => (a j).p) (fun j => (a j).l))
    (M := of fun j l => (a j).row l)
    (fun j b => tiny_cluster h (a j).p (a j).mono (a j).lim b)).mp
      (z _ _ fun j => (a j).mono)

theorem Boxed.thin_limit (h : Boxed Z v) (u : Fin k → I)
    (l : Fin k → ℕ → ℕ) (hl : ∀ j, StrictMono (l j)) :
    ∀ᶠ i in atTop, Tendsto (fun N => (sampleMatrix Z u l i N).det) atTop
      (𝓝 ((of fun j => v (u j) (l j i)).det)) := by
  have a : ∀ᶠ i in atTop, ∀ j, Tendsto (Z (u j) (l j i)) atTop
      (𝓝 (v (u j) (l j i))) := by
    rw [eventually_all]
    exact fun j => (hl j).tendsto_atTop.eventually (h.inner (u j))
  filter_upwards [a] with i hi
  have hc : Continuous (fun A : Matrix (Fin k) (Fin k) ℂ => A.det) := continuous_id.matrix_det
  exact (hc.tendsto _).comp
    (show Tendsto (sampleMatrix Z u l i) atTop (𝓝 (of fun j => v (u j) (l j i))) from
      tendsto_pi_nhds.mpr hi)

/-! Equivalence of the period tests and a single fixed dependence for all probes. -/

theorem thin_of_relation (h : Boxed Z v) (hc : c ≠ 0)
    (e : ∀ p, IterLim (fun i N => Z p i N ⬝ᵥ c) 0) : Thin Z := by
  intro u l hl
  apply tiny_of_inner (h.thin_limit u l hl)
  choose K hk hm using h.compact
  let a := fun (i : ℕ) (j : Fin k) => v (u j) (l j i)
  have ka : IsCompact (Set.univ.pi (fun j => K (u j))) :=
    isCompact_univ_pi fun j => hk (u j)
  have ma : ∀ᶠ i in atTop, a i ∈ Set.univ.pi (fun j => K (u j)) := by
    have g : ∀ᶠ i in atTop, ∀ j, v (u j) (l j i) ∈ K (u j) := by
      rw [eventually_all]
      exact fun j => (hl j).tendsto_atTop.eventually (hm (u j))
    exact g.mono fun i hi j _ => hi j
  have cont : Continuous (fun b : Fin k → Fin k → ℂ => (of b).det) :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  apply cluster_test ka ma cont
  intro b q hq t
  have z := (cluster_iff h c).mp e
  have f (j : Fin k) : b j ⬝ᵥ c = 0 :=
    z ⟨u j, l j ∘ q, (hl j).comp hq, b j, tendsto_pi_nhds.mp t j⟩
  exact (singular_iff b).mpr ⟨c,hc,f⟩ id

theorem thin_iff (h : Boxed Z v) :
    Thin Z ↔ ∃ c : Fin k → ℂ, c ≠ 0 ∧ ∀ p, IterLim (fun i N => Z p i N ⬝ᵥ c) 0 := by
  constructor
  · exact Thin.relation h
  rintro ⟨c,hc,e⟩
  exact thin_of_relation h hc e

#print axioms DerivativeFields.Boxed
#print axioms DerivativeFields.cluster_test
#print axioms DerivativeFields.iter_iff
#print axioms DerivativeFields.tiny_of_inner
#print axioms DerivativeFields.Cluster
#print axioms DerivativeFields.dot_continuous
#print axioms DerivativeFields.cluster_iff
#print axioms DerivativeFields.tiny_cluster
#print axioms DerivativeFields.annihilator
#print axioms DerivativeFields.singular_iff
#print axioms DerivativeFields.sampleMatrix
#print axioms DerivativeFields.Thin
#print axioms DerivativeFields.Thin.relation
#print axioms DerivativeFields.Boxed.thin_limit
#print axioms DerivativeFields.thin_of_relation
#print axioms DerivativeFields.thin_iff

end DerivativeFields
end

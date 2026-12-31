import DerivativeFields.PeriodLimits
import DerivativeFields.Saturation
import DerivativeFields.Uniformity

/-! # Saturation and the prescribed schedule -/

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
open scoped ContDiff
open LatticeGap.Xi LatticeDag.Xi
variable {f : Fin k → Test} {x : Fin k → E4} {j : Fin k}
variable {P : Programme} {E : Euclid P} {R' : Renormalization P.tr}
variable {s : Selection P.R} {D : Module.End ℂ Label}
open XuGap.ActualFiniteSU2OverlapU01

section
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
open Module
variable {d : ℕ → ℕ}
open Matrix
variable {U : Fin k → Fam} {c : Fin k → ℂ}

/-! Rank tests on the original ordinary fields, including spectator profiles. -/

structure Context (A : Submodule ℂ Fam) where
  k : ℕ
  G : Fin k → Fam
  f : Fin k → Test
  j : Fin k
  admitted : ∀ i, G i ∈ A
  sep : OneMap.Separated f

def Context.measure (p : Context A) (tr : Trajectory) (i N : ℕ) : Dual ℂ Fam where
  toFun F := OneMap.corr tr i N (update p.G p.j F) p.f
  map_add' := OneMap.corr_add i N p.G p.f p.j
  map_smul' := OneMap.corr_smul i N p.G p.f p.j

theorem null_iff (ha : F ∈ A) :
    F ∈ OneMap.null tr A ↔
      ∀ p : Context A, IterLim (fun i N => p.measure tr i N F) 0 := by
  constructor
  · intro h p
    exact h.2 p.k _ p.f p.j (upd_mem p.admitted p.j ha) p.sep (by simp)
  intro h
  refine ⟨ha, fun k G f j hg hf e => ?_⟩
  have a := h ⟨k,G,f,j,hg,hf⟩
  change IterLim (fun i N => OneMap.corr tr i N (update G j F) f) 0 at a
  rwa [← e, update_eq_self] at a

def ordinary (tr : Trajectory) (A : Submodule ℂ Fam) (U : Fin k → Fam)
    (p : Context A) (i N : ℕ) (j : Fin k) : ℂ := p.measure tr i N (U j)

theorem null_combination (ha : ∀ j, U j ∈ A) (c : Fin k → ℂ) :
    (∑ j, c j • sample tr A k U j) = 0 ↔
      ∀ p, IterLim (fun i N => ordinary tr A U p i N ⬝ᵥ c) 0 := by
  have hm : ∑ j, c j • U j ∈ A := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (ha j)
  rw [show (∑ j, c j • sample tr A k U j) =
      (OneMap.null tr A).mkQ (∑ j, c j • U j) by simp only [map_sum, map_smul, sample],
    show (OneMap.null tr A).mkQ (∑ j, c j • U j) = 0 ↔ _ from
      Submodule.Quotient.mk_eq_zero _, null_iff hm]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, ordinary, mul_comm (c _)]

/-! Only the inner limits and a possibly different eventual bound for each ordinary word. -/

def Windows (tr : Trajectory) (A : Submodule ℂ Fam) : Prop :=
  ∀ n, ∀ F ∈ A, OneMap.Good tr n F → ∀ p : Context A, ∃ (x : ℕ → ℂ) (C : ℝ),
    (∀ᶠ i in atTop, Tendsto (fun N => p.measure tr i N F) atTop (𝓝 (x i))) ∧
    ∀ᶠ i in atTop, ‖x i‖ ≤ C

theorem Windows.boxes (h : Windows tr A) (ha : ∀ j, U j ∈ A)
    (hg : ∀ j, OneMap.Good tr n (U j)) :
    ∃ v, Boxed (ordinary tr A U) v := by
  choose x C hi hb using fun (p : Context A) (j : Fin k) => h n _ (ha j) (hg j) p
  refine ⟨fun p i j => x p j i, ?_, ?_⟩
  · intro p
    have e : ∀ᶠ i in atTop, ∀ j, Tendsto (fun N => p.measure tr i N (U j))
        atTop (𝓝 (x p j i)) := by
      rw [eventually_all]
      exact hi p
    exact e.mono fun i h' => tendsto_pi_nhds.mpr h'
  intro p
  refine ⟨Set.univ.pi (fun j => Metric.closedBall (0 : ℂ) (C p j)),
    isCompact_univ_pi (fun j => isCompact_closedBall _ _), ?_⟩
  have e : ∀ᶠ i in atTop, ∀ j, ‖x p j i‖ ≤ C p j := by
    rw [eventually_all]
    exact hb p
  exact e.mono fun i h' j _ => by simpa using h' j

theorem ordinary_iff (h : Windows tr A) (ha : ∀ j, U j ∈ A)
    (hg : ∀ j, OneMap.Good tr n (U j)) :
    Thin (ordinary tr A U) ↔ ¬ LinearIndependent ℂ (sample tr A k U) := by
  obtain ⟨v,hv⟩ := h.boxes ha hg
  rw [thin_iff hv, Fintype.linearIndependent_iff]
  constructor
  · rintro ⟨c,hc,e⟩ hi
    exact hc (funext (hi c ((null_combination ha c).mpr e)))
  intro hn
  by_contra e
  apply hn
  intro c hc j
  by_contra h'
  exact e ⟨c, fun he => h' (congrFun he j), (null_combination ha c).mp hc⟩

/-! Upper and lower period tests for the original unretuned schedule. -/

def SmallMinors (tr : Trajectory) (A : Submodule ℂ Fam) (n d : ℕ) : Prop :=
  ∀ U : Fin (d+1) → Fam, (∀ j, U j ∈ A) → (∀ j, OneMap.Good tr n (U j)) →
    Thin (ordinary tr A U)

def LargeMinor (R : Renormalization tr) (A : Submodule ℂ Fam) (n d : ℕ) : Prop :=
  ∃ W : Fin d → Label, (∀ j, W j ∈ Label.dim n) ∧
    ¬ Thin (ordinary tr A (fam R ∘ W))

theorem small_iff (h : Windows tr A) (n k : ℕ) :
    SmallMinors tr A n k ↔ Upper tr A n k :=
  forall_congr' fun _ => forall_congr' fun a => forall_congr' fun g =>
    ordinary_iff h a g

theorem large_iff (h : Windows tr A) (ha : ∀ V ∈ Label.dim n, fam R V ∈ A) (k : ℕ) :
    LargeMinor R A n k ↔ Lower R A n k := by
  refine exists_congr fun W => and_congr_right fun hw => ?_
  rw [ordinary_iff (U := fam R ∘ W) h (fun j => ha _ (hw j)) (fun j => good_fam _ (hw j)),
    not_not]

/-- The lower test requires one witness to a residual bounded away from zero.
The periods can be chosen separately, the lattice spacing must be the same within a matrix. -/
theorem large_witness :
    LargeMinor R A n k ↔ ∃ W : Fin k → Label, (∀ j, W j ∈ Label.dim n) ∧
      ∃ u l, (∀ j, StrictMono (l j)) ∧ ∃ ε : ℝ, 0 < ε ∧
        ∃ᶠ i in atTop, ∃ᶠ N in atTop,
          ε ≤ ‖(sampleMatrix (ordinary tr A (fam R ∘ W)) u l i N).det‖ := by
  simp only [LargeMinor, Thin, Tiny, not_forall, exists_prop, not_eventually, not_lt]

end

section
variable {F : OneMap.Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ OneMap.Fam} {B : ℕ → Submodule ℂ OneMap.Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] OneMap.Fam}
open LatticeDag.Construct
variable {O : Selection P.R → Moves} {H : Selection P.R → Points} {Y : Ordered.Fields P}
open LatticeDag.BoundsSplit
variable {notes : Notes P.tr} {aux : LatticeGap.Xi.Auxiliary P}
variable {K : ℕ → Renormalization P.tr}
open LatticeOpen
open LatticeDag.Split hiding Fam
variable {names : FieldNodes.Names}
open Module

/-! Only existence separately at each level. No coherence of the schedules is assumed. -/

/-- Tests on the ordinary unselected spacings and periods. In particular there is
no fitted derivative, comparison between levels, or operation on a limit field here. -/
structure Data (tr : Trajectory) (A : Submodule ℂ OneMap.Fam) : Prop extends Stable A where
  inner : Windows tr A
  upper : ∀ n, SmallMinors tr A n (freeSize n)
  attain : ∀ n, ∃ R : Renormalization tr, OneMap.Covariant R ∧
    (∀ V ∈ Label.dim n, fam R V ∈ A) ∧ LargeMinor R A n (freeSize n)

theorem Data.levels (h : Data tr A) : ∃ J : ℕ → Renormalization tr, Saturated J A freeSize := by
  choose J hc ha hl using h.attain
  refine ⟨J, h.toStable, ha, ?_, ?_, fun n => (small_iff h.inner n _).mp (h.upper n),
    fun n => (large_iff h.inner (ha n) _).mp (hl n)⟩
  · intro n V _
    rw [(hc n).par, sub_self]
    exact zero_mem _
  intro n a V _
  rw [(hc n).refl, sub_self]
  exact zero_mem _

structure Complete (R : Renormalization tr) (A : Submodule ℂ OneMap.Fam) : Prop where
  cov : OneMap.Covariant R
  admitted : ∀ V, fam R V ∈ A
  full : ∀ n, Exhausts R A n
  count : ∀ n, finrank ℂ (invisible R A n) = finrank ℂ ↥(freeNull ⊓ Label.dim n)

theorem one_schedule (h : Data tr A) :
    ∃ R : Renormalization tr, ∃ (L : Fin 4 → Module.End ℂ Label) (hd : ∀ μ, Raises (L μ)),
      Complete R A ∧ ∀ t, Uniform ⟨tr, R, t⟩ A L hd := by
  obtain ⟨J,hJ⟩ := h.levels
  obtain ⟨R,L,hd,c,full,e,u⟩ := synthesis hJ
  exact ⟨R,L,hd,⟨c.cov,c.covers.admitted,full,e⟩,u⟩

end

section
variable {F : Fam} {i N : ℕ} {γ : List (Fin 4)}
variable {A : Submodule ℂ Fam} {B : ℕ → Submodule ℂ Fam}
open LatticeDag.Symmetry
variable {a b : Fin 4}
open OneChoice
variable {J : ℕ → Renormalization tr} {q : ℕ → Module.End ℂ Label}
variable {M : ℕ → Label →ₗ[ℂ] Fam}
open Module
variable {d : ℕ → ℕ}

/-! Necessity of the ordinary tests for saturation of the prescribed space. -/

theorem Complete.rank (h : Complete R A) (n : ℕ) :
    finrank ℂ (LinearMap.range (observed R A n)) = freeSize n := by
  have e := rank_null R A n
  rw [h.count] at e
  unfold freeSize
  omega

theorem Complete.upper (h : Complete R A) (n : ℕ) : Upper tr A n (freeSize n) := by
  intro U ha hg hi
  have a : Submodule.span ℂ (Set.range (sample tr A (freeSize n+1) U)) ≤
      LinearMap.range (observed R A n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨V, hv, e⟩ := h.full n _ (ha j) (hg j)
    exact ⟨⟨V,hv⟩, (Submodule.Quotient.eq _).mpr e⟩
  have b := Submodule.finrank_mono a
  rw [finrank_span_eq_card hi, Fintype.card_fin, h.rank] at b
  exact (Nat.not_succ_le_self _) b

theorem Complete.lower (h : Complete R A) (n : ℕ) : Lower R A n (freeSize n) :=
  independent_list R A n _ (h.rank n).ge

theorem Complete.data (h : Complete R A) (s : Stable A) (w : Windows tr A) : Data tr A :=
  ⟨s,w,fun n => (small_iff w n _).mpr (h.upper n),
    fun n => ⟨R,h.cov,fun V _ => h.admitted V,
      (large_iff w (n := n) (fun V _ => h.admitted V) _).mpr (h.lower n)⟩⟩

theorem data_iff (s : Stable A) (w : Windows tr A) :
    Data tr A ↔ ∃ R : Renormalization tr, Complete R A := by
  constructor
  · intro a
    obtain ⟨R,_,_,h,-⟩ := one_schedule a
    exact ⟨R,h⟩
  rintro ⟨_,h⟩
  exact h.data s w

/-! Preserve an already prescribed ordinary schedule when it passes the same tests. -/

def FixedTests (R : Renormalization tr) (A : Submodule ℂ Fam) : Prop :=
  (∀ n, SmallMinors tr A n (freeSize n)) ∧ (∀ n, LargeMinor R A n (freeSize n))

theorem fixed_saturation (s : Stable A) (w : Windows tr A) (hc : Covariant R)
    (ha : ∀ V, fam R V ∈ A) (b : FixedTests R A) :
    Saturated (fun _ => R) A freeSize := by
  refine ⟨s, fun _ V _ => ha V, ?_, ?_, fun n => (small_iff w n _).mp (b.1 n),
    fun n => (large_iff w (fun V _ => ha V) _).mp (b.2 n)⟩
  · intro n V _
    rw [hc.par, sub_self]
    exact zero_mem _
  intro n a V _
  rw [hc.refl, sub_self]
  exact zero_mem _

theorem same_schedule (h : Saturated (fun _ => R) A d) (hc : Covariant R) :
    Coherent (fun _ => R) A R := by
  have a (V : Label) : fam R V ∈ A := by
    obtain ⟨n, hn⟩ := exists_dim V
    exact h.fields n V hn
  refine ⟨hc, fun _ _ hv => seen_label R A hv, fun _ => ?_,
    fun _ _ hv => seen_label R A hv, ?_, fun _ => le_rfl⟩
  · apply sup_le _ (show OneMap.null tr A ≤ A from fun _ hx => hx.1)
    rintro _ ⟨V, -, rfl⟩
    exact a V
  intro μ n F hF
  obtain ⟨_, ⟨V, hV, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hF
  rw [map_add]
  obtain ⟨W,hw,he⟩ := h.levels.higher μ n V hV
  exact add_mem (seen_mod he (seen_label R A hw)) (Submodule.mem_sup_right (h.d μ _ hz))

theorem fixed_iff (s : Stable A) (w : Windows tr A) (hc : Covariant R)
    (ha : ∀ V, fam R V ∈ A) :
    FixedTests R A ↔ Complete R A := by
  constructor
  · intro b
    have h := fixed_saturation s w hc ha b
    have e := same_schedule h hc
    exact ⟨hc,ha,h.full e,free_count h e⟩
  intro h
  exact ⟨fun n => (small_iff w n _).mpr (h.upper n),
    fun n => (large_iff w (fun V _ => ha V) _).mpr (h.lower n)⟩

theorem fixed_uniform (s : Stable A) (w : Windows P.tr A) (hc : Covariant P.R)
    (ha : ∀ V, fam P.R V ∈ A) (b : FixedTests P.R A) :
    ∃ L hd, Uniform P A L hd := by
  have h := fixed_saturation s w hc ha b
  exact uniform_of_saturation h (same_schedule h hc)

end

#print axioms DerivativeFields.Context
#print axioms DerivativeFields.Context.measure
#print axioms DerivativeFields.null_iff
#print axioms DerivativeFields.ordinary
#print axioms DerivativeFields.null_combination
#print axioms DerivativeFields.Windows
#print axioms DerivativeFields.Windows.boxes
#print axioms DerivativeFields.ordinary_iff
#print axioms DerivativeFields.SmallMinors
#print axioms DerivativeFields.LargeMinor
#print axioms DerivativeFields.small_iff
#print axioms DerivativeFields.large_iff
#print axioms DerivativeFields.large_witness
#print axioms DerivativeFields.Data
#print axioms DerivativeFields.Data.levels
#print axioms DerivativeFields.Complete
#print axioms DerivativeFields.one_schedule
#print axioms DerivativeFields.Complete.rank
#print axioms DerivativeFields.Complete.upper
#print axioms DerivativeFields.Complete.lower
#print axioms DerivativeFields.Complete.data
#print axioms DerivativeFields.data_iff
#print axioms DerivativeFields.FixedTests
#print axioms DerivativeFields.fixed_saturation
#print axioms DerivativeFields.same_schedule
#print axioms DerivativeFields.fixed_iff
#print axioms DerivativeFields.fixed_uniform

end DerivativeFields
end

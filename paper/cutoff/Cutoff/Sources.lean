import Cutoff.Stars
import Cutoff.Fiber
import Cutoff.Exclusion

/-! # All target insertions are unchanged by the transverse rotations -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

lemma faces_fixed (x y : Lattice N) (g : SU2) (U : GaugeField (N*2)) (i j : Fin 4) :
    plaquette (kick x g * U) (fineSite y) i j = plaquette U (fineSite y) i j := by
  have a (v : Fin 4) : (fineSite y,v) ≠ (base x,0) :=
    fun h => off_site x y (congrArg Prod.fst h)
  have b (v w : Fin 4) : (fineSite y + unitStep v,w) ≠ (base x,0) :=
    fun h => off_axis x y v (congrArg Prod.fst h)
  simp only [plaquette,Pi.mul_apply,kick_off x g (a _),kick_off x g (b _ _),one_mul]

lemma fields_fixed (x y : Lattice N) (g : SU2) (U : GaugeField (N*2)) (l : Field) :
    latticeField y (kick x g * U) l = latticeField y U l := by
  cases l with
  | bilinear => rfl
  | strength => simp only [latticeField,fieldStrength,faces_fixed]

variable {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)

theorem order_fixed (y : Fin k → Lattice N) (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    insertion Z l y (kick x g * U) = insertion Z l y U := by
  simp only [insertion,fields_fixed]

/-- The full position sum in the target, before the gauge integration.
No separation, parity or bound on the matrix entries is used. -/
def smeared (a : ℝ) (f : (Fin k → Space) → ℂ) (U : GaugeField (N*2)) : Grassmann N :=
  ∑ y : Fin k → Lattice N, ((a:ℂ)^(4*k) * f (fun j => position a (y j))) • insertion Z l y U

lemma smeared_smooth (a : ℝ) (f : (Fin k → Space) → ℂ) :
    Smooth (smeared (N:=N) Z l a f) :=
  Smooth.sum _ (fun y => (smooth_const _).smul (insertion_smooth Z l y))

theorem smeared_fixed (a : ℝ) (f : (Fin k → Space) → ℂ)
    (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    smeared Z l a f (kick x g * U) = smeared Z l a f U := by
  simp only [smeared,order_fixed]

/-- Keep the original order: multiplication by the Gaussian is on the left. -/
def reading (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : ℂ :=
  evaluate (fermionLinks U) (O U)

lemma reading_fixed {O : GaugeField (N*2) → Grassmann N}
    (e : ∀ x g U, O (kick x g * U) = O U)
    (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) :
    reading O (kick x g * U) = reading O U := by
  rw [reading,links_fixed,e,reading]

end Paper.FermionFiber
end

/-! ## Exact undivided reading of the target's position sum -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable {c : SU2 → ℝ} (h : IsCutoff c) (β : ℝ) {O : GaugeField (N*2) → Grassmann N}

lemma read_integral :
    latticeIntegral β c O =
      ∫ U, (wilsonWeight β c U:ℂ) * reading O U ∂gaugeMeasure (N*2) := rfl

include h in
lemma read_finite (t : Tame O) :
    Integrable (fun U => (wilsonWeight β c U:ℂ) * reading O U) (gaugeMeasure (N*2)) :=
  (step03 (N:=N)).2.2.2 β c h O t

lemma read_event (S : Set (GaugeField (N*2))) (m : MeasurableSet S) :
    latticeIntegral β c (S.indicator O) =
      ∫ U in S, (wilsonWeight β c U:ℂ) * reading O U ∂gaugeMeasure (N*2) := by
  rw [read_integral,←integral_indicator m]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [reading]
  by_cases a : U ∈ S
  · simp only [Set.indicator_of_mem a]
  simp [Set.indicator_of_notMem a]

variable {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (a : ℝ) (f : (Fin k → Space) → ℂ)

include h in
theorem smeared_eval :
    latticeCorrelation (N:=N) a β c Z l f = expectation (N:=N) β c (smeared Z l a f) := by
  let p (y : Fin k → Lattice N) := (a:ℂ)^(4*k) * f (fun j => position a (y j))
  let A := fun y (U : GaugeField (N*2)) =>
    (wilsonWeight β c U:ℂ) * reading (insertion Z l y) U
  have r : latticeIntegral β c (smeared (N:=N) Z l a f) =
      ∑ y : Fin k → Lattice N, p y * latticeIntegral β c (insertion Z l y) := by
    have e (U : GaugeField (N*2)) :
        (wilsonWeight β c U:ℂ) * reading (smeared Z l a f) U =
        ∑ y, p y * A y U := by
      simp only [smeared,p,A,reading,map_sum,map_smul,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [read_integral,e]
    rw [integral_finsetSum _ (fun y _ => (read_finite h β (insertion_smooth Z l y).tame).const_mul (p y))]
    exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  rw [expectation,r,Finset.sum_div,latticeCorrelation]
  exact Finset.sum_congr rfl fun y _ => (mul_div_assoc _ _ _).symm

end Paper.FermionFiber
end

/-! ## Exclusion for the absolute value after evaluating the ordered Grassmann word -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable {c : SU2 → ℝ} (h : IsCutoff c)

def absolute (β : ℝ) (c : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N)
    (U : GaugeField (N*2)) : ℝ := ‖(wilsonWeight β c U:ℂ) * reading O U‖

include h in
lemma absolute_eq (β : ℝ) (O : GaugeField (N*2) → Grassmann N) :
    absolute β c O = fun U => wilsonWeight β c U * ‖reading O U‖ := by
  funext U
  rw [absolute,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ wilsonWeight β c U from (wilsonFamily N β h).nonneg U)]

include h in
/-- The bound is independent of the degree, the coefficients, and the
test, and hence permits matrices and source orders depending on the cutoff. -/
theorem exclude_absolute {C δ : ℝ} (u : 0 < C) (d : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → β ≤ C * Real.log (N.val:ℝ) →
      t ≤ r → ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
      (∀ x g U, O (kick x g * U) = O U) →
      (∫ U in hard N t, absolute β c O U ∂gaugeMeasure (N*2)) ≤
        Real.exp (-((N.val:ℝ) ^ (4 - δ) / (2 * 4 ^ 8))) *
          (∫ U, absolute β c O U ∂gaugeMeasure (N*2)) := by
  obtain ⟨r,p,a⟩ := exclude_fixed h (show 0 < δ / (8*C) from by positivity)
  refine ⟨r,p,?_⟩
  intro N β t b l s O i e
  have j : Integrable (absolute β c O) (gaugeMeasure (N*2)) := (read_finite h β i).norm
  have v : 0 ≤ ∫ U, absolute β c O U ∂gaugeMeasure (N*2) :=
    integral_nonneg (fun _ => norm_nonneg _)
  apply le_trans _ (mul_le_mul_of_nonneg_right (decay d u b l) v)
  rw [le_inv_mul_iff₀ (by positivity),absolute_eq h]
  rw [absolute_eq h] at j
  exact a N β t b s id continuous_id (fun _ _ _ => rfl) (fun U => ‖reading O U‖)
    (fun x g U => congrArg norm (reading_fixed e x g U)) (fun _ _ => norm_nonneg _) j

include h in
theorem smeared_exclusion {C δ : ℝ} (u : 0 < C) (d : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ (N : ℕ+) (β t : ℝ), 0 ≤ β → β ≤ C * Real.log (N.val:ℝ) →
      t ≤ r → ∀ (k : ℕ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
        (a : ℝ) (f : (Fin k → Space) → ℂ),
      ‖latticeIntegral β c ((hard N t).indicator (smeared Z l a f))‖ ≤
        Real.exp (-((N.val:ℝ) ^ (4 - δ) / (2 * 4 ^ 8))) *
          (∫ U, absolute β c (smeared Z l a f) U ∂gaugeMeasure (N*2)) := by
  obtain ⟨r,p,v⟩ := exclude_absolute h u d
  refine ⟨r,p,?_⟩
  intro N β t b w e k Z l a f
  rw [read_event _ _ (hard_closed ..).measurableSet]
  exact (norm_integral_le_integral_norm _).trans
    (v N β t b w e _ (smeared_smooth Z l a f).tame (smeared_fixed Z l a f))

end Paper.FermionFiber
end

/-! ## Every partial hard restriction has a nonzero denominator -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

lemma hard_free {t : ℝ} (p : 0 < t) :
    hard N t ∈ 𝓝 (trivialField (N*2)) := by
  change ∀ᶠ U in 𝓝 (trivialField (N*2)), U ∈ hard N t
  simp only [hard_iff]
  refine eventually_all.mpr fun z => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => ?_
  have s : Continuous fun U : GaugeField (N*2) => size (plaquette U z i j) :=
    ((continuous_subtype_val.comp (plaquette_continuous z i j)).sub continuous_const).norm
  have d : size (plaquette (trivialField (N*2)) z i j) < t := by
    rw [plaquette_trivial]
    simpa [size] using p
  exact (s.continuousAt.eventually (gt_mem_nhds d)).mono fun _ v _ => v.le

variable {c : SU2 → ℝ} (h : IsCutoff c) (β : ℝ)
include h

lemma free_occupied : ∀ᶠ U in 𝓝 (trivialField (N*2)), 0 < vacuum N β c U := by
  let w := wilsonFamily N β h
  have e := w.continuous.continuousAt.eventually (lt_mem_nhds w.free)
  have g : {U | Regular (fermionLinks U)} ∈ 𝓝 (trivialField (N*2)) :=
    e.mono fun U a => w.regular U a.ne'
  have a : ContinuousAt
      (fun U => (gluinoIntegral (opposite N) (fermionLinks U) 0 0).re) (trivialField (N*2)) :=
    Complex.continuous_re.continuousAt.comp
      (((integral_continuous (opposite N) 0 0).comp links_continuous.continuousOn
        (fun _ k => k)).continuousAt g)
  have y : 0 < (gluinoIntegral (opposite N) (fermionLinks (trivialField (N*2))) 0 0).re := by
    rw [links_trivial]
    exact (Complex.lt_def.mp (gluino_free _)).1
  exact (e.and (a.eventually (lt_mem_nhds y))).mono fun _ u => mul_pos u.1 u.2

theorem retained_pos {S : Set (GaugeField (N*2))} (m : MeasurableSet S)
    (a : S ∈ 𝓝 (trivialField (N*2))) :
    0 < ∫ U in S, vacuum N β c U ∂gaugeMeasure (N*2) := by
  rw [←integral_indicator m,integral_pos_iff_support_of_nonneg
    (Set.indicator_nonneg fun _ _ => vacuum_nonneg h β _) ((vacuum_sum h β).1.indicator m)]
  refine Measure.measure_pos_of_mem_nhds (gaugeMeasure (N*2)) (x:=trivialField (N*2)) ?_
  apply Filter.mem_of_superset (inter_mem a (free_occupied (N:=N) h β))
  intro U d
  rw [Function.mem_support,Set.indicator_of_mem d.1]
  exact d.2.ne'

theorem retained_ne {S : Set (GaugeField (N*2))} (m : MeasurableSet S)
    (a : S ∈ 𝓝 (trivialField (N*2))) :
    latticeIntegral β c (S.indicator (fun _ => (1:Grassmann N))) ≠ 0 := by
  rw [event_eval h β S m]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (retained_pos h β m a).ne') mass_ne

end Paper.FermionFiber
end

/-! ## Effect of imposing one more restriction on a normalized reading -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

variable (β : ℝ) (c : SU2 → ℝ)

def undivided (S : Set (GaugeField (N*2))) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  latticeIntegral β c (S.indicator O)

def restricted (S : Set (GaugeField (N*2))) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  undivided β c S O / undivided β c S 1

lemma uncut (O : GaugeField (N*2) → Grassmann N) :
    restricted β c Set.univ O = expectation β c O := by
  simp only [restricted,undivided,Set.indicator_univ]
  rfl

variable {c} (h : IsCutoff c) {S A : Set (GaugeField (N*2))}
    {O : GaugeField (N*2) → Grassmann N}
include h

lemma split_source (m : MeasurableSet S) (n : MeasurableSet A) (s : Tame O) :
    undivided β c (S ∩ A) O + undivided β c (S \ A) O = undivided β c S O := by
  unfold undivided
  rw [read_event _ _ (m.inter n),read_event _ _ (m.diff n),read_event _ _ m]
  exact integral_inter_add_sdiff n (read_finite h β s).integrableOn

/-- The numerator is centered before integrating over the discarded
part. Neither the Gaussian at one field nor its Pfaffian is inverted. -/
theorem response (m : MeasurableSet S) (n : MeasurableSet A)
    (p : S ∩ A ∈ 𝓝 (trivialField (N*2))) (s : Tame O) :
    restricted β c S O - restricted β c (S ∩ A) O =
      (undivided β c (S \ A) O -
        restricted β c S O * undivided β c (S \ A) 1) / undivided β c (S ∩ A) 1 := by
  have a : undivided β c S 1 ≠ 0 :=
    retained_ne h β m (Filter.mem_of_superset p Set.inter_subset_left)
  have b : undivided β c (S ∩ A) 1 ≠ 0 := retained_ne h β (m.inter n) p
  have i := split_source β h m n s
  have j := split_source (N:=N) β h m n (tame_const (1:Grassmann N))
  change undivided β c (S ∩ A) 1 + undivided β c (S \ A) 1 = undivided β c S 1 at j
  have e : restricted β c S O * undivided β c S 1 = undivided β c S O :=
    div_mul_cancel₀ _ a
  rw [←j,mul_add,←i] at e
  rw [eq_div_iff b,sub_mul,show restricted β c (S ∩ A) O * undivided β c (S ∩ A) 1 =
    undivided β c (S ∩ A) O from div_mul_cancel₀ _ b]
  linear_combination e

theorem response_norm (m : MeasurableSet S) (n : MeasurableSet A)
    (p : S ∩ A ∈ 𝓝 (trivialField (N*2))) (s : Tame O) (B : ℝ) :
    ‖restricted β c S O - restricted β c (S ∩ A) O‖ ≤ B ↔
      ‖undivided β c (S \ A) O - restricted β c S O * undivided β c (S \ A) 1‖ ≤
        B * ‖undivided β c (S ∩ A) 1‖ := by
  have b : undivided β c (S ∩ A) 1 ≠ 0 := retained_ne h β (m.inter n) p
  rw [response β h m n p s,norm_div,div_le_iff₀ (norm_pos_iff.mpr b)]

end Paper.FermionFiber
end

/-! ## Exact telescoping in any order of the fine faces -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset

/-- Only prefixes of a single ordering enter the estimate. -/
lemma telescope {ι : Type*} [DecidableEq ι] (n : ι → ℕ) (a : Function.Injective n)
    (f : Finset ι → ℂ) (s : Finset ι) :
    f ∅ - f s =
      ∑ p ∈ s, (f (s.filter fun y => n y < n p) -
        f (insert p (s.filter fun y => n y < n p))) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨p,m,l⟩ := exists_max_image s n h
      have e : s.filter (fun y => n y < n p) = s.erase p := by
        ext y
        rw [mem_filter,mem_erase]
        constructor
        · exact fun v => ⟨fun b => v.2.ne (congrArg n b),v.1⟩
        exact fun v => ⟨v.2,lt_of_le_of_ne (l y v.2) (fun r => v.1 (a r))⟩
      have u (y) (v : y ∈ s.erase p) :
          (s.erase p).filter (fun z => n z < n y) = s.filter (fun z => n z < n y) := by
        ext z
        simp only [mem_filter,mem_erase]
        constructor
        · exact fun q => ⟨q.1.2,q.2⟩
        exact fun q => ⟨⟨fun r => (q.2.trans_le (l y (mem_erase.mp v).2)).ne
          (congrArg n r),q.1⟩,q.2⟩
      rw [←sum_erase_add _ _ m,e,insert_erase m]
      have t := ih _ (erase_ssubset m)
      rw [show f ∅ - f s = f ∅ - f (s.erase p) + (f (s.erase p) - f s) by abel,t]
      exact congrArg (· + _) (sum_congr rfl fun y v => by rw [u y v])
    rw [not_nonempty_iff_eq_empty.mp h]
    simp

open YM.CF

abbrev FineFace (N : ℕ+) := YM.Lattice.Face (ZMod (N*2:ℕ+).val)

def pass (t : ℝ) (p : FineFace N) : Set (GaugeField (N*2)) :=
  {U | SU.group.chord (YM.Lattice.faceValue (fun e => toE (U e)) p) ≤ t}

def partialCut (t : ℝ) (s : Finset (FineFace N)) : Set (GaugeField (N*2)) :=
  ⋂ p ∈ s, pass t p

lemma pass_closed (t : ℝ) (p : FineFace N) : IsClosed (pass t p) := by
  obtain ⟨z,⟨⟨i,j⟩,ij⟩⟩ := p
  simp only [pass,flow_face _ z i j ij]
  apply isClosed_le _ continuous_const
  exact ((continuous_subtype_val.comp (plaquette_continuous z i j)).sub continuous_const).norm

lemma partial_closed (t : ℝ) (s : Finset (FineFace N)) : IsClosed (partialCut t s) :=
  isClosed_iInter fun p => isClosed_iInter fun _ => pass_closed t p

lemma partial_free {t : ℝ} (a : 0 < t) (s : Finset (FineFace N)) :
    partialCut t s ∈ 𝓝 (trivialField (N*2)) := by
  apply Filter.mem_of_superset (hard_free a)
  intro U h
  exact Set.mem_iInter.mpr fun p => Set.mem_iInter.mpr fun _ => h p

lemma partial_insert (t : ℝ) (s : Finset (FineFace N)) (p : FineFace N) :
    partialCut t (insert p s) = partialCut t s ∩ pass t p := by
  rw [partialCut,Finset.set_biInter_insert,Set.inter_comm]
  rfl

lemma partial_full (t : ℝ) : partialCut (N:=N) t univ = hard N t := by
  ext U
  simp only [partialCut,Set.mem_iInter,Finset.mem_univ,forall_const,pass,hard,Set.mem_setOf_eq]

end Paper.FermionFiber
end

/-! ## Signed sum of connected tests for the original correlation -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset
variable (β : ℝ) (c : SU2 → ℝ) (t : ℝ) (O : GaugeField (N*2) → Grassmann N)

/-- The discarded source, with the retained mean subtracted exactly. -/
def loss (s : Finset (FineFace N)) (p : FineFace N) : ℂ :=
  undivided β c (partialCut t s \ pass t p) O -
    restricted β c (partialCut t s) O * undivided β c (partialCut t s \ pass t p) 1

def increment (s : Finset (FineFace N)) (p : FineFace N) : ℂ :=
  loss β c t O s p / undivided β c (partialCut t (insert p s)) 1

variable {c t O} (h : IsCutoff c) (a : 0 < t)
include h a

lemma denominator_ne (s : Finset (FineFace N)) :
    undivided β c (partialCut t s) 1 ≠ 0 :=
  retained_ne h β (partial_closed ..).measurableSet (partial_free a s)

theorem increment_eq (v : Tame O) (s : Finset (FineFace N)) (p : FineFace N) :
    restricted β c (partialCut t s) O - restricted β c (partialCut t (insert p s)) O =
      increment β c t O s p := by
  have d := partial_free a (insert p s)
  rw [partial_insert] at d
  rw [increment,loss,partial_insert]
  exact response β h (partial_closed ..).measurableSet (pass_closed ..).measurableSet d v

theorem all_increments (v : Tame O) (n : FineFace N → ℕ) (w : Function.Injective n) :
    expectation β c O - restricted β c (hard N t) O =
      ∑ p, increment β c t O (univ.filter fun y => n y < n p) p := by
  have e : partialCut (N:=N) t ∅ = Set.univ := by simp [partialCut]
  have z := telescope n w (fun s => restricted β c (partialCut t s) O) univ
  rw [e,uncut,partial_full] at z
  exact z.trans (sum_congr rfl fun p _ => increment_eq β h a v _ p)

theorem target_change {k : ℕ} (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (d : ℝ) (f : (Fin k → Space) → ℂ) (n : FineFace N → ℕ) (w : Function.Injective n) :
    latticeCorrelation (N:=N) d β c Z l f - restricted β c (hard N t) (smeared Z l d f) =
      ∑ p, increment β c t (smeared Z l d f) (univ.filter fun y => n y < n p) p := by
  rw [smeared_eval h]
  exact all_increments β h a (smeared_smooth Z l d f).tame n w

end Paper.FermionFiber
end

/-! ## The exact comparison criterion for the smooth weight restricted to the hard event -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

open Finset

variable {ι : Type*} {b : Filter ι} {N : ι → ℕ+} {k : ℕ} {c : SU2 → ℝ}
  (β t d : ι → ℝ) (Z : ι → Matrix Field Field ℂ)
  (l : Fin k → Field) (f : (Fin k → Space) → ℂ)
  (n : ∀ i, FineFace (N i) → ℕ)
  (h : IsCutoff c) (a : ∀ᶠ i in b, 0 < t i)
  (w : ∀ i, Function.Injective (n i))
include h a w

/-- With the restricted limit fixed, the signed sum criterion is necessary
and sufficient. It does not require separate bounds on its summands. -/
theorem transfer_iff {v : ℂ}
    (u : Tendsto (fun i => restricted (β i) c (hard (N i) (t i))
      (smeared (Z i) l (d i) f)) b (𝓝 v)) :
    Tendsto (fun i => latticeCorrelation (N:=N i) (d i) (β i) c (Z i) l f) b (𝓝 v) ↔
      Tendsto (fun i => ∑ p, increment (β i) c (t i) (smeared (Z i) l (d i) f)
        (univ.filter fun y => n i y < n i p) p) b (𝓝 0) := by
  constructor
  · intro m
    have e := m.sub u
    rw [sub_self] at e
    exact e.congr' (a.mono fun i z => target_change _ h z _ _ _ _ _ (w i))
  intro m
  have e := m.add u
  rw [zero_add] at e
  refine e.congr' (a.mono fun i z => ?_)
  exact (sub_add_cancel _ _).symm.trans
    (congrArg (· + _) (target_change (β i) h z (Z i) l (d i) f _ (w i))) |>.symm

/-- Only prefixes of the chosen order are tested. The bound acts on the
centered *undivided* numerator for one discarded face at a time. -/
theorem transfer {v : ℂ}
    (u : Tendsto (fun i => restricted (β i) c (hard (N i) (t i))
      (smeared (Z i) l (d i) f)) b (𝓝 v))
    (B : ∀ i, FineFace (N i) → ℝ)
    (q : ∀ᶠ i in b, ∀ p, let s := univ.filter fun y => n i y < n i p
      ‖loss (β i) c (t i) (smeared (Z i) l (d i) f) s p‖ ≤
        B i p * ‖undivided (β i) c (partialCut (t i) (insert p s)) 1‖)
    (r : Tendsto (fun i => ∑ p, B i p) b (𝓝 0)) :
    Tendsto (fun i => latticeCorrelation (N:=N i) (d i) (β i) c (Z i) l f) b (𝓝 v) := by
  refine (transfer_iff β t d Z l f n h a w u).mpr (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [a,q] with i p z
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun y _ => ?_
  rw [increment,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denominator_ne _ h p _))]
  exact z y

end Paper.FermionFiber
end

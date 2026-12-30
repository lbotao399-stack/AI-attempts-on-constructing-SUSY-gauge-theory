import LatticeDag.Compact

/-! # The lattice correlation functions are multilinear and continuous in the test functions -/

noncomputable section
open Filter Topology Function SchwartzMap Set GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
namespace LatticeDag.ChargeWitness
open LatticeDag.Compact

theorem multi_continuous {S : Type*} [Fintype S] {k : ℕ} (Φ : MultilinearMap ℂ (fun _ : Fin k => S → ℂ) ℂ) : Continuous Φ := by
  classical
  have e : ∀ c : Fin k → S → ℂ, Φ c = ∑ r : Fin k → S, (∏ i, c i (r i)) * Φ fun i => Pi.single (r i) 1 := fun c => by
    have h : c = fun i => ∑ q, c i q • (Pi.single q 1 : S → ℂ) := by
      funext i q; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => MultilinearMap.map_smul_univ Φ _ _
  rw [show (Φ : (Fin k → S → ℂ) → ℂ) = _ from funext e]
  fun_prop

variable {tr : Trajectory} (R : Renormalization tr)

theorem field_add_right (i N : ℕ) (V : Label) (f g : Test) :
    R.field i N V (f + g) = R.field i N V f + R.field i N V g := by
  simp only [field_eq, smear_add_right, expect_add _ _ (good_smear R i N V f) (good_smear R i N V g), map_add]
  funext U; simp only [Pi.add_apply, Pi.sub_apply]; abel

theorem upd_right (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) (a : Fin k) (x : Test) [DecidableEq (Fin k)] :
    (fun j => R.field i N (V j) (update f a x j)) = update (fun j => R.field i N (V j) (f j)) a (R.field i N (V a) x) := by
  funext j
  by_cases e : j = a
  · subst e; simp
  · simp [update_of_ne e]

/-- The correlation functions as a multilinear map of the test functions. -/
def corrT (i N : ℕ) {k : ℕ} (V : Fin k → Label) : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ where
  toFun f := R.corr i N V f
  map_update_add' f a x y := by
    simp only [corr_eq, upd_right, field_add_right]
    convert ev_add i N _ (fun j => good_field R i N (V j) (f j)) a (good_field R i N (V a) x) (good_field R i N (V a) y)
  map_update_smul' f a c x := by
    simp only [corr_eq, upd_right, LatticeDag.Compact.field_smul_right]
    convert ev_smul i N _ a c (R.field i N (V a) x)

theorem corrT_apply (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Fin k → Test) : corrT R i N V f = R.corr i N V f := rfl

/-- The numbers of `f` that the lattice sees. -/
abbrev Slots (i N : ℕ) {k : ℕ} (V : Fin k → Label) := Site (tr.size i N) × ↥(Finset.univ.biUnion fun j => (R.ren i N (V j)).support)

def read (i N : ℕ) {k : ℕ} (V : Fin k → Label) (f : Test) : Slots R i N V → ℂ := fun q => profile q.2.1 f (tr.pos i N q.1)

/-- One term of a smeared field. -/
def part (i N : ℕ) (V : Label) (x : Site (tr.size i N)) (γ : List (Fin 4)) : Config (tr.size i N) → Obs (tr.size i N) :=
  (tr.a N ^ 4 : ℂ) • ((fun U => polyAt (tr.a N) U x (R.ren i N V γ)) -
    fun _ => algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) fun U => polyAt (tr.a N) U x (R.ren i N V γ)))

theorem good_part (i N : ℕ) (V : Label) (x γ) : part R i N V x γ ∈ Good (tr.size i N) :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (good_poly _ x _) (good_const _))

theorem expect_sum {n : ℕ} [NeZero n] (β m : ℝ) {ι : Type*} (s : Finset ι) (A : ι → Config n → Obs n) (h : ∀ q, A q ∈ Good n) :
    expect β m (∑ q ∈ s, A q) = ∑ q ∈ s, expect β m (A q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := LatticeDag.Compact.expect_smul (n := n) β m 0 0
    simpa using this
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, expect_add _ _ (h a) (Submodule.sum_mem _ fun q _ => h q), ih]

theorem field_part (i N : ℕ) {k : ℕ} (V : Fin k → Label) (j : Fin k) (f : Test) :
    R.field i N (V j) f = ∑ q : Slots R i N V, read R i N V f q • part R i N (V j) q.1 q.2 := by
  classical
  set T := Finset.univ.biUnion fun j => (R.ren i N (V j)).support
  have e : R.smear i N (V j) f = ∑ q : Slots R i N V, (read R i N V f q * (tr.a N ^ 4 : ℂ)) •
      fun U => polyAt (tr.a N) U q.1 (R.ren i N (V j) q.2) := by
    funext U
    rw [Fintype.sum_prod_type]
    simp only [Renormalization.smear, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finsupp.sum_of_support_subset (s := T) _ (Finset.subset_biUnion_of_mem (fun j => (R.ren i N (V j)).support) (Finset.mem_univ j)) _
      (fun γ _ => by simp), Finset.smul_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [read, smul_smul, mul_comm]
  rw [field_eq, e, expect_sum _ _ _ _ fun q => Submodule.smul_mem _ _ (good_poly _ _ _)]
  simp only [LatticeDag.Compact.expect_smul]
  funext U
  simp only [part, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sum, map_mul, smul_sub, Finset.sum_sub_distrib, smul_smul]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun q _ => ?_)
  rw [Algebra.smul_def, map_mul]

/-- An expectation of products of combinations of fixed functions is multilinear in the coefficients. -/
def comb (i N : ℕ) {k : ℕ} {S : Type*} [Fintype S] (G : Fin k → S → Config (tr.size i N) → Obs (tr.size i N))
    (hG : ∀ j q, G j q ∈ Good (tr.size i N)) : MultilinearMap ℂ (fun _ : Fin k => S → ℂ) ℂ :=
  have gs : ∀ (j : Fin k) (c : S → ℂ), (∑ q, c q • G j q) ∈ Good (tr.size i N) := fun j c =>
    Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (hG j q)
  have up : ∀ [DecidableEq (Fin k)] (c : Fin k → S → ℂ) (a : Fin k) (x : S → ℂ),
      (fun j => ∑ q, update c a x j q • G j q) = update (fun j => ∑ q, c j q • G j q) a (∑ q, x q • G a q) := fun c a x => by
    funext j
    by_cases e : j = a
    · subst e; simp
    · simp [update_of_ne e]
  { toFun := fun c => ev i N fun j => ∑ q, c j q • G j q
    map_update_add' := fun c a x y => by
      simp only [up, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      convert ev_add i N _ (fun j => gs j (c j)) a (gs a x) (gs a y)
    map_update_smul' := fun c a z x => by
      have e : ∑ q, (z • x) q • G a q = z • ∑ q, x q • G a q := by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]
      simp only [up, e]
      convert ev_smul i N (fun j => ∑ q, c j q • G j q) a z (∑ q, x q • G a q) }

theorem corrT_continuous (i N : ℕ) {k : ℕ} (V : Fin k → Label) : Continuous (corrT R i N V) := by
  let Φ := comb i N (fun j (q : Slots R i N V) => part R i N (V j) q.1 q.2) fun j q => good_part R i N _ _ _
  have e : (corrT R i N V : (Fin k → Test) → ℂ) = fun f => Φ fun j => read R i N V (f j) := by
    funext f
    rw [corrT_apply, corr_eq]
    exact congrArg _ (funext fun j => field_part R i N V j (f j))
  rw [e]
  refine (multi_continuous Φ).comp (continuous_pi fun j => continuous_pi fun q => ?_)
  have pc : ∀ γ : List (Fin 4), Continuous (profile γ) := fun γ => by
    induction γ with
    | nil => exact continuous_id
    | cons μ γ ih => exact (SchwartzMap.pderivCLM ℂ _).continuous.comp ih
  exact ((BoundedContinuousFunction.continuous_eval_const (x := tr.pos i N q.1)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous).comp ((pc _).comp (continuous_apply j))

end LatticeDag.ChargeWitness

import Recon.Proof.WordForm
import GoT.Proof.ExpansionMotion

/-! # The node `WordOrbit`: the orbits of words under translations are smooth, and `mom` is the generator

The test functions with one finite supremum of seminorms as norm are the normed space `Nm S`. The orbit of a test function is a smooth curve in it,
and a word is a continuous multilinear map of its test functions. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon
namespace StOrbit

/-! ## Test functions with one norm -/

/-- Test functions, normed by the supremum of the seminorms in `S` and the seminorm `(0, 0)`. -/
def Nm (_ : Finset (ℕ × ℕ)) : Type := Test

variable {S : Finset (ℕ × ℕ)}

instance : AddCommGroup (Nm S) := inferInstanceAs (AddCommGroup Test)
instance : Module ℂ (Nm S) := inferInstanceAs (Module ℂ Test)

/-- The identity map into the normed space. -/
def toN (S : Finset (ℕ × ℕ)) : Test ≃ₗ[ℂ] Nm S := LinearEquiv.refl ℂ Test

instance : Norm (Nm S) := ⟨fun f => (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) ((toN S).symm f)⟩

theorem norm_def (f : Test) : ‖toN S f‖ = (insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ) f := rfl

theorem core : NormedSpace.Core ℂ (Nm S) where
  norm_nonneg f := apply_nonneg _ _
  norm_smul c f := map_smul_eq_mul ((insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ)) c ((toN S).symm f)
  norm_triangle f g := map_add_le_add ((insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ)) ((toN S).symm f) ((toN S).symm g)
  norm_eq_zero_iff f := by
    refine ⟨fun h => ?_, fun h => by subst h; exact map_zero ((insert (0, 0) S).sup (schwartzSeminormFamily ℂ E4 ℂ))⟩
    have a : SchwartzMap.seminorm ℂ 0 0 ((toN S).symm f) ≤ 0 :=
      (Seminorm.le_finset_sup_apply (p := schwartzSeminormFamily ℂ E4 ℂ) (Finset.mem_insert_self (0, 0) S)).trans h.le
    refine (toN S).symm.injective (SchwartzMap.ext fun x => ?_)
    exact norm_le_zero_iff.1 ((SchwartzMap.norm_le_seminorm ℂ _ x).trans a)

instance : NormedAddCommGroup (Nm S) := NormedAddCommGroup.ofCore core
instance : NormedSpace ℂ (Nm S) := NormedSpace.ofCore core

/-! ## The orbit of a test function -/

theorem tr_add (x y : E4) (h : Test) : Deriv.tr (x + y) h = Deriv.tr y (Deriv.tr x h) := by
  ext z; simp only [SchwartzMap.compSubConstCLM_apply]; congr 1; abel

/-- The derivative of the orbit at zero. -/
def der (S : Finset (ℕ × ℕ)) (h : Test) : E4 →L[ℝ] Nm S := LinearMap.toContinuousLinearMap
  { toFun := fun y => toN S (-(∂_{y} h))
    map_add' := fun y z => by
      rw [← map_add]
      refine congrArg _ (SchwartzMap.ext fun x => ?_)
      change -(fderiv ℝ h x (y + z)) = -(fderiv ℝ h x y) + -(fderiv ℝ h x z)
      rw [map_add, neg_add]
    map_smul' := fun c y => by
      change toN S _ = (c : ℂ) • toN S _
      rw [← map_smul]
      refine congrArg _ (SchwartzMap.ext fun x => ?_)
      change -(fderiv ℝ h x (c • y)) = (c : ℂ) * -(fderiv ℝ h x y)
      rw [map_smul, real_smul, mul_neg] }

theorem der_apply (h : Test) (y : E4) : der S h y = toN S (-(∂_{y} h)) := rfl

theorem deriv_zero (h : Test) : HasFDerivAt (fun x => toN S (Deriv.tr x h)) (der S h) 0 := by
  obtain ⟨D, D0, hD⟩ := ExpansionMotion.second_sup' (insert (0, 0) S) h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have o : (fun y : E4 => ‖y‖ ^ 2) =o[𝓝 0] fun y : E4 => y := by
    simpa using Asymptotics.isLittleO_norm_pow_id (E' := E4) one_lt_two
  refine Asymptotics.IsBigO.trans_isLittleO (Asymptotics.IsBigO.of_bound D ?_) o
  filter_upwards [Metric.closedBall_mem_nhds (0 : E4) one_pos] with y hy
  have e : toN S (Deriv.tr (0 + y) h) - toN S (Deriv.tr 0 h) - der S h y = toN S (Deriv.tr y h - h + ∂_{y} h) := by
    rw [der_apply, zero_add, Deriv.tr_zero, ← map_sub, ← map_sub, sub_neg_eq_add]
  rw [e, norm_def, norm_pow, norm_norm]
  exact hD y (by simpa using hy)

theorem deriv_at (h : Test) (x : E4) : HasFDerivAt (fun x => toN S (Deriv.tr x h)) (der S (Deriv.tr x h)) x := by
  have a := deriv_zero (S := S) (Deriv.tr x h)
  have b : HasFDerivAt (fun z : E4 => z - x) (ContinuousLinearMap.id ℝ E4) x := (hasFDerivAt_id x).sub_const x
  have c := HasFDerivAt.comp (f := fun z : E4 => z - x) x (by simpa only [sub_self] using a) b
  rw [ContinuousLinearMap.comp_id] at c
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change _ = toN S (Deriv.tr (z - x) (Deriv.tr x h))
  rw [← tr_add, add_sub_cancel]

theorem orbit_smooth (n : ℕ) : ∀ h : Test, ContDiff ℝ n (fun x => toN S (Deriv.tr x h)) := by
  induction n with
  | zero => exact fun h => contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (deriv_at h x).continuousAt)
  | succ n ih =>
    intro h
    push_cast
    refine contDiff_succ_iff_fderiv_apply.2 ⟨fun x => (deriv_at h x).differentiableAt, by simp, fun y => ?_⟩
    have e : (fun x => fderiv ℝ (fun x => toN S (Deriv.tr x h)) x y) = fun x => toN S (Deriv.tr x (-(∂_{y} h))) := by
      funext x
      rw [(deriv_at h x).fderiv, der_apply, Deriv.ld_tr, map_neg (Deriv.tr x)]
    rw [e]
    exact ih _

/-! ## Multilinear maps -/

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem form_orbit {n : ℕ} (J : MultilinearMap ℂ (fun _ : Fin n => Test) H) {C : ℝ} (hC : 0 ≤ C)
    (b : ∀ h, ‖J h‖ ≤ C * ∏ i, S.sup (schwartzSeminormFamily ℂ E4 ℂ) (h i)) (h : Fin n → Test) :
    ContDiff ℝ ∞ (fun x => J fun i => Deriv.tr x (h i)) ∧
    ∀ y, fderiv ℝ (fun x => J fun i => Deriv.tr x (h i)) 0 y = ∑ i, J (Function.update h i (-(∂_{y} (h i)))) := by
  let J₁ : MultilinearMap ℂ (fun _ : Fin n => Nm S) H := J.compLinearMap fun _ => ((toN S).symm : Nm S →ₗ[ℂ] Test)
  let J₂ : ContinuousMultilinearMap ℂ (fun _ : Fin n => Nm S) H := J₁.mkContinuous C fun g => by
    refine (b fun i => (toN S).symm (g i)).trans ?_
    gcongr with i
    exact Finset.sup_mono (f := schwartzSeminormFamily ℂ E4 ℂ) (Finset.subset_insert (0, 0) S) ((toN S).symm (g i))
  let Q := J₂.restrictScalars ℝ
  let g (x : E4) (i : Fin n) : Nm S := toN S (Deriv.tr x (h i))
  have e : (fun x => J fun i => Deriv.tr x (h i)) = fun x => Q (g x) := rfl
  rw [e]
  refine ⟨Q.contDiff.comp (contDiff_pi.2 fun i => contDiff_infty.2 fun n => orbit_smooth n (h i)), fun y => ?_⟩
  have d : HasFDerivAt g (ContinuousLinearMap.pi fun i => der S (h i)) 0 := hasFDerivAt_pi.2 fun i => deriv_zero (h i)
  have k := (Q.hasFDerivAt (g 0)).comp 0 d
  rw [show (fun x => Q (g x)) = Q ∘ g from rfl, k.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change J (fun j => (toN S).symm (Function.update (g 0) i (toN S (-(∂_{y} (h i)))) j)) = _
  congr 1
  funext j
  by_cases q : j = i
  · subst q; simp
  · simp [q, g, Deriv.tr_zero]

/-! ## Words -/

variable {T : Theory}

/-- The momentum of a word as a sum over its letters. -/
theorem momWord_sum (μ : Fin 4) (l : List (T.L × Test)) : momWord μ l =
    ∑ i : Fin l.length, Finsupp.single (l.set i ((l.get i).1, -(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} (l.get i).2)) (1 : ℂ) := by
  induction l with
  | nil => simp [momWord]
  | cons p l ih =>
    rw [momWord, ih, map_sum, add_comm]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length) _).symm
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

/-- The same for a word given by functions. -/
theorem momWord_ofFn (μ : Fin 4) {n : ℕ} (V : Fin n → T.L) (h : Fin n → Test) : momWord μ (List.ofFn fun i => (V i, h i)) =
    ∑ i, Finsupp.single (List.ofFn fun j => (V j, Function.update h i (-(pc μ) • ∂_{EuclideanSpace.single μ (1 : ℝ)} (h i)) j)) (1 : ℂ) := by
  rw [momWord_sum]
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => ?_
  rw [WordF.ofFn_letter]
  simp
  rfl

end StOrbit

open StOrbit

theorem wordOrbit : WordOrbit := by
  intro T K m ν reg H _ _ _ r hr X
  induction X using Finsupp.induction_linear with
  | zero => exact ⟨by simpa using contDiff_const, fun μ => by simp⟩
  | add X Y a b =>
    have e : (fun x => r (shift T x (X + Y))) = fun x => r (shift T x X) + r (shift T x Y) := by funext x; simp only [map_add]
    refine ⟨e ▸ a.1.add b.1, fun μ => ?_⟩
    rw [e, fderiv_add (a.1.differentiable (by simp) 0) (b.1.differentiable (by simp) 0), ContinuousLinearMap.add_apply, smul_add, a.2, b.2,
      map_add, map_add]
  | single l c =>
    obtain ⟨n, p, rfl⟩ : ∃ (n : ℕ) (p : Fin n → T.L × Test), l = List.ofFn p := ⟨_, _, (List.ofFn_get l).symm⟩
    obtain ⟨J, C, S, hC, hJ, b⟩ := wordForm reg hr fun i => (p i).1
    obtain ⟨s, d⟩ := form_orbit J hC b fun i => (p i).2
    have e : (fun x => r (shift T x (Finsupp.single (List.ofFn p) c))) = fun x => c • J fun i => Deriv.tr x (p i).2 := by
      funext x
      rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hJ, List.map_ofFn, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      rfl
    refine ⟨e ▸ s.const_smul c, fun μ => ?_⟩
    rw [e, fderiv_const_smul (s.differentiable (by simp) 0), ContinuousLinearMap.smul_apply, d, mom, Finsupp.linearCombination_single, map_smul,
      smul_comm]
    congr 1
    have q := momWord_ofFn (T := T) μ (fun i => (p i).1) fun i => (p i).2
    simp only [Prod.mk.eta] at q
    rw [q, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hJ, ← MultilinearMap.map_update_smul, smul_neg, neg_smul]

example : WordOrbit := wordOrbit

end Recon

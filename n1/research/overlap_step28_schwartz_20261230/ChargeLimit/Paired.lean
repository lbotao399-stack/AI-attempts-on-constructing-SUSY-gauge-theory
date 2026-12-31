import ChargeLimit.Uniform
import ChargeLimit.Current
import ChargeLimit.Plateau
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Combine a current and its actual formal adjoint in a real Hilbert
space. Orthogonality of *this pair* follows from graded locality. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit
lemma cost_mono {s t : Finset (ℕ × ℕ)} (h : s ⊆ t) (f : Test) : cost s f ≤ cost t f :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => apply_nonneg _ _

namespace Physical
variable {T : QuantumTheory} {F G : Test → Op T}

lemma OddForm.add_test (h : OddForm T F) (W : Kinematics T) (f g : Test) :
    F (f+g) = F f + F g := by
  have he := h.sub W (f+g) g
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

lemma OddForm.real_smul (h : OddForm T F) (W : Kinematics T) (r : ℝ) (f : Test) :
    F (r • f) = (r:ℂ) • F f := by
  induction h generalizing f with
  | zero => simp
  | field l _ =>
    have he : r • f = (r:ℂ) • f := by ext x; simp [Complex.real_smul]
    rw [he]
    exact LinearMap.ext fun u => field_smul W l _ _ u
  | add _ _ ih ik => simp only [ih,ik,smul_add]
  | smul z _ ih => simp only [ih,smul_comm z]
  | conj _ ih =>
    have he : mirror (r • f) = r • mirror f := by ext x; simp [Complex.real_smul]
    simp only [he,ih]

/-- Single vacuum insertions are norm-continuous on the Schwartz space,
also when only the weak temperedness axiom is supplied. -/
lemma OddForm.cost_bound (h : OddForm T F) (W : Kinematics T) (ht : Tempered T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ f : Test,
      ‖F f (vacuum W)‖ ≤ C * cost s f := by
  induction h with
  | zero => exact ⟨0,le_rfl,∅,fun _ => by simp⟩
  | field l hp =>
    obtain ⟨k,C,hC,s,hb⟩ := uniform_cost (fun _ => insertion W [] l (vacuum W))
      (fun _ => continuous_insertion W ht [] l (vacuum W)) (fun _ => Growth.const _)
    exact ⟨C,hC,s,fun f => by simpa [length,insertion,product] using hb f 0⟩
  | add _ _ ih ik =>
    obtain ⟨C,hC,s,h⟩ := ih
    obtain ⟨D,hD,t,k⟩ := ik
    refine ⟨C+D,by positivity,s ∪ t,fun f => ?_⟩
    rw [LinearMap.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h f).trans (mul_le_mul_of_nonneg_left (cost_mono Finset.subset_union_left f) hC))
      ((k f).trans (mul_le_mul_of_nonneg_left (cost_mono Finset.subset_union_right f) hD)))
  | smul z _ ih =>
    obtain ⟨C,hC,s,h⟩ := ih
    refine ⟨‖z‖*C,by positivity,s,fun f => ?_⟩
    rw [LinearMap.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h f) (norm_nonneg _)
  | conj _ ih =>
    obtain ⟨C,hC,s,h⟩ := ih
    exact ⟨C,hC,s,fun f => by simpa [cost] using h (mirror f)⟩

abbrev Double (T : QuantumTheory) := WithLp 2 (T.H × T.H)
scoped instance doubleReal (T : QuantumTheory) : InnerProductSpace ℝ (Double T) :=
  InnerProductSpace.complexToReal

structure Paired (T : QuantumTheory) where
  left : Test → Op T
  right : Test → Op T
  odd : OddForm T left
  oddStar : OddForm T right
  adj : ∀ f, Adj (left f) (right f)

def currents (W : Kinematics T) (z y : ℂ) (α : Fin 2) : Paired T where
  left := T.supercurrent z y 3 (Fin.castAdd 2 α)
  right := currentStar T z y 3 (Fin.castAdd 2 α)
  odd := current_odd ..
  oddStar := star_odd ..
  adj := current_adj W _ _ _ _

namespace Paired
variable (P : Paired T) (W : Kinematics T)

def Xv : Test →ₗ[ℝ] Double T where
  toFun f := WithLp.toLp 2 ((P.left f (vacuum W):T.H),(P.right f (vacuum W):T.H))
  map_add' f g := by
    rw [P.odd.add_test W,P.oddStar.add_test W]
    rfl
  map_smul' r f := by
    rw [P.odd.real_smul W,P.oddStar.real_smul W]
    rfl

lemma inner (f g : Test) :
    ⟪P.Xv W f,P.Xv W g⟫_ℝ =
      (⟪(P.left f (vacuum W):T.H),(P.left g (vacuum W):T.H)⟫_ℂ +
       ⟪(P.right g (vacuum W):T.H),(P.right f (vacuum W):T.H)⟫_ℂ).re := by
  change (⟪(P.left f (vacuum W):T.H),(P.left g (vacuum W):T.H)⟫_ℂ +
    ⟪(P.right f (vacuum W):T.H),(P.right g (vacuum W):T.H)⟫_ℂ).re = _
  rw [Complex.add_re,Complex.add_re]
  congr 1
  exact inner_re_symm (𝕜 := ℂ) (P.right f (vacuum W):T.H) (P.right g (vacuum W):T.H)

/-- The scalar needed for row cancellation, as a vacuum expectation
of the compact anticommutator. -/
lemma anticommutator (f g : Test) :
    ⟪P.Xv W f,P.Xv W g⟫_ℝ =
      (⟪T.vacuum,((P.right f * P.left g + P.left g * P.right f) (vacuum W):T.H)⟫_ℂ).re := by
  rw [P.inner W,(P.adj f).symm _ _,P.adj g _ _]
  simp only [LinearMap.add_apply,Module.End.mul_apply,Submodule.coe_add,inner_add_right]
  rfl

theorem orthogonal (f g : Test) (h : Swap true true (P.right f) (P.left g)) :
    ⟪P.Xv W f,P.Xv W g⟫_ℝ = 0 := by
  rw [P.anticommutator W]
  have he : P.right f * P.left g = -(P.left g * P.right f) := by
    change P.right f * P.left g = (-1:ℂ) • (P.left g * P.right f) at h
    apply LinearMap.ext
    intro u
    rw [h, LinearMap.smul_apply, neg_one_smul, LinearMap.neg_apply]
  rw [he,neg_add_cancel]
  simp

theorem local_orthogonal {a b : Spatial} {r : ℝ} (hr : 0 < r) (hab : 6*r ≤ ‖a-b‖)
    {f g : Test} (hf : Within a r f) (hg : Within b r g) :
    ⟪P.Xv W f,P.Xv W g⟫_ℝ = 0 :=
  P.orthogonal W f g ((P.oddStar.localAt hf).swap W hr hab (P.odd.localAt hg))

def tr (a : Spatial) (f : Test) : Test := f.compSubConstCLM ℂ (point a)
@[simp] lemma tr_apply (a : Spatial) (f : Test) (x : X) : tr a f x = f (x-point a) := rfl

lemma shift (a : Spatial) (f : Test) :
    P.Xv W (tr a f) = WithLp.toLp 2
      ((shifts W).U a (P.left f (vacuum W)),(shifts W).U a (P.right f (vacuum W))) := by
  have he : move W a (vacuum W) = vacuum W := fixed W _ _
  have hl := P.odd.translate W a f (vacuum W)
  have hr := P.oddStar.translate W a f (vacuum W)
  rw [he] at hl hr
  change WithLp.toLp 2 ((P.left _ _ : T.H),(P.right _ _ : T.H)) = _
  unfold tr
  rw [← hl,← hr]
  rfl

lemma shift_inner (a : Spatial) (f g : Test) :
    ⟪P.Xv W (tr a f),P.Xv W (tr a g)⟫_ℝ = ⟪P.Xv W f,P.Xv W g⟫_ℝ := by
  rw [P.shift W,P.shift W]
  change (⟪(shifts W).U a (P.left f (vacuum W)),(shifts W).U a (P.left g (vacuum W))⟫_ℂ +
    ⟪(shifts W).U a (P.right f (vacuum W)),(shifts W).U a (P.right g (vacuum W))⟫_ℂ).re = _
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map]
  rfl

lemma shift_norm (a : Spatial) (f : Test) : ‖P.Xv W (tr a f)‖ = ‖P.Xv W f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,P.shift_inner W]

lemma components (a : Spatial) (f : Test) :
    ‖(shifts W).U a (P.left f (vacuum W)) - P.left f (vacuum W)‖ ≤
      ‖P.Xv W (tr a f - f)‖ ∧
    ‖(shifts W).U a (P.right f (vacuum W)) - P.right f (vacuum W)‖ ≤
      ‖P.Xv W (tr a f - f)‖ := by
  have h := And.intro (WithLp.norm_fst_le T.H (P.Xv W (tr a f) - P.Xv W f))
    (WithLp.norm_snd_le T.H (P.Xv W (tr a f) - P.Xv W f))
  rw [map_sub,P.shift W]
  rw [P.shift W] at h
  exact h

lemma cost_bound (ht : Tempered T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ s : Finset (ℕ × ℕ), ∀ f, ‖P.Xv W f‖ ≤ C * cost s f := by
  obtain ⟨C,hC,s,h⟩ := P.odd.cost_bound W ht
  obtain ⟨D,hD,t,k⟩ := P.oddStar.cost_bound W ht
  refine ⟨C+D,by positivity,s ∪ t,fun f => ?_⟩
  have he : ‖P.Xv W f‖ ≤ ‖P.left f (vacuum W)‖ + ‖P.right f (vacuum W)‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖P.left f (vacuum W)‖^2 + ‖P.right f (vacuum W)‖^2 ≤ _
    nlinarith [mul_nonneg (norm_nonneg (P.left f (vacuum W))) (norm_nonneg (P.right f (vacuum W)))]
  rw [add_mul]
  exact he.trans (add_le_add
    ((h f).trans (mul_le_mul_of_nonneg_left (cost_mono Finset.subset_union_left f) hC))
    ((k f).trans (mul_le_mul_of_nonneg_left (cost_mono Finset.subset_union_right f) hD)))

end Paired
end ChargeLimit.Physical

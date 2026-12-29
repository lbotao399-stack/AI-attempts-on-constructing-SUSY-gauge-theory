import WardDag.LorentzModel
import WardDag.LorentzCover
import WardDag.GroupFacts
import WardLib.ModelKin
import GoT.Stmt.CalculusLaws
import GoT.Stmt.EnergyDense
import GoT.Lib.Lorentz
import GoT.Proof.LowLorentz
open scoped ComplexConjugate InnerProductSpace
open Complex Matrix
noncomputable section
namespace GoT.WardProof
namespace LorentzModel
open Ward GoT.Lorentz XuGap

/-- The momentum with lower components `k`. -/
def up (k : FourMomentum) : E4 := (WithLp.equiv 2 _).symm (Fin.cons k.1 fun i => -k.2 i)
theorem low_up (k) : lowMomentum (up k) = k := by
  refine Prod.ext rfl ?_
  ext i; simp [lowMomentum, splitPosition, up]
theorem up_low (p) : up (lowMomentum p) = p := by
  ext i; refine Fin.cases ?_ (fun k => ?_) i <;> simp [lowMomentum, splitPosition, up]
theorem low_cont : Continuous lowMomentum := splitPosition_continuous.fst.prodMk splitPosition_continuous.snd.neg
theorem up_cont : Continuous up := by
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp (continuous_pi fun i => ?_)
  refine Fin.cases ?_ (fun k => ?_) i
  · exact continuous_fst
  · exact (continuous_apply k |>.comp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).continuous.comp continuous_snd)).neg

theorem low_norm (p : E4) : ‖(lowMomentum p).2‖ ^ 2 = spaceSq p := by
  rw [lowMomentum, norm_neg, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [splitPosition, spaceSq]
theorem cone_iff (p : E4) : p ∈ forwardCone ↔ ‖(lowMomentum p).2‖ ≤ (lowMomentum p).1 := by
  constructor
  · intro c; exact le_of_sq_le_sq (by rw [low_norm]; exact c.2) c.1
  · intro c
    refine ⟨(norm_nonneg _).trans c, ?_⟩
    rw [← low_norm]; exact pow_le_pow_left₀ (norm_nonneg _) c 2

/-- The motion of lower momenta. -/
def mom (A : SL2) (k : FourMomentum) : FourMomentum := lowMomentum (lorentz A (up k))
theorem mom_low (A p) : mom A (lowMomentum p) = lowMomentum (lorentz A p) := by rw [mom, up_low]

/-- `|p₀ component of a cone vector|` controls all of it. -/
theorem time_le (A : SL2) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ forwardCone, |lorentz A p 0| ≤ K * p 0 := by
  refine ⟨‖(lorE A : E4 →L[ℝ] E4)‖ * 2, by positivity, fun p hp => ?_⟩
  have n : ‖p‖ ≤ 2 * p 0 := by
    refine le_of_sq_le_sq ?_ (by linarith [hp.1])
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fin.sum_univ_succ]
    have := hp.2
    simp only [spaceSq] at this
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (p 0)]
  calc _ = ‖lorentz A p 0‖ := rfl
    _ ≤ ‖lorentz A p‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖(lorE A : E4 →L[ℝ] E4)‖ * ‖p‖ := (lorE A : E4 →L[ℝ] E4).le_opNorm p
    _ ≤ _ := by rw [mul_assoc]; gcongr

theorem time_nonneg (A : SL2) {p : E4} (hp : p ∈ forwardCone) : 0 ≤ lorentz A p 0 := by
  have t := lorentz_time A p
  obtain ⟨e0, e1, e2, e3⟩ := mink_entries p
  have hs : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by simpa [spaceSq, Fin.sum_univ_three] using hp.2
  have p0 := hp.1
  have h3 := abs_le.mp (abs_le_of_sq_le_sq (show p 3 ^ 2 ≤ p 0 ^ 2 by nlinarith) p0)
  have k (a b : ℂ) : 0 ≤ normSq a * (p 0 + p 3) + normSq b * (p 0 - p 3) + 2 * (a * conj b * ⟨p 1, -p 2⟩).re :=
    LowLorentz.pair_nonneg (normSq_nonneg _) (normSq_nonneg _) (by linarith) (by linarith)
      (by rw [normSq_mul, normSq_conj]) (by rw [normSq_apply]; change p 1 * p 1 + -p 2 * -p 2 ≤ _; nlinarith)
  have k0 := k (A.1 0 0) (A.1 0 1)
  have k1 := k (A.1 1 0) (A.1 1 1)
  have t' := congrArg Complex.re t
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, e0, e1, e2, e3, star_def, add_re,
    mul_re, add_im, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, normSq_apply] at t' k0 k1
  nlinarith

theorem mom_cone (A : SL2) {k : FourMomentum} (h : ‖k.2‖ ≤ k.1) : lorentz A (up k) ∈ forwardCone := by
  have c : up k ∈ forwardCone := (cone_iff _).mpr (by rwa [low_up])
  refine ⟨time_nonneg A c, ?_⟩
  have := lorentz_sq A (up k)
  linarith [c.2]

theorem bdd {f} (hf : XuGap.BoundedSymbol f) : BddSymbol fun p => f (lowMomentum p) :=
  ⟨hf.1.comp low_cont.measurable, hf.2.imp fun _ h p => h _⟩

theorem mom_cont (A : SL2) : Continuous (mom A) :=
  low_cont.comp ((lorE A).continuous.comp up_cont)

/-- The unitary `U(A)` moves the calculus by `mom A`. -/
def motion {T : Theory} (b : Base T) (A : SL2) : SpectralMotion b.J (mom A) where
  W := T.U.lor A
  continuous := mom_cont A
  implement f hf v := by
    have hg : BoundedSymbol (f ∘ mom A) := ⟨hf.1.comp (mom_cont A).measurable, hf.2.imp fun _ h _ => h _⟩
    rw [b.read _ hf, b.read _ hg, ← b.K.covariant A _ (bdd hf)]
    simp only [Function.comp, mom_low]

def action (cov : Ward.LorentzCover) {T : Theory} (b : Base T) : LorentzAction b.J SL2 where
  momentum := mom
  position A := (lorE A).toLinearEquiv
  motion := motion b
  continuous v := T.U.lor_continuous v
  one v := by change T.U.lor 1 v = v; rw [map_one]; rfl
  product A B v := by change T.U.lor (A * B) v = T.U.lor A (T.U.lor B v); rw [map_mul]; rfl
  dual A x k := by
    obtain ⟨p, rfl⟩ : ∃ p, lowMomentum p = k := ⟨up k, low_up k⟩
    rw [mom_low, WardLib.ModelKin.wave, WardLib.ModelKin.wave]
    exact congrArg (fun r : ℝ => cexp (I * (r : ℂ))) (mdot_lorentz A x p)
  cone A k h := (cone_iff _).mp (mom_cone A h)
  mass A k := by
    obtain ⟨p, rfl⟩ : ∃ p, lowMomentum p = k := ⟨up k, low_up k⟩
    rw [mom_low, low_norm, low_norm]
    exact lorentz_sq A p
  unitMomentum k := by rw [mom, lorentz_one, low_up]
  productMomentum A B k := by rw [mom, mom, mom, up_low, lorentz_mul]
  rotation R hR := by
    obtain ⟨A, h⟩ := cov.1 R hR
    exact ⟨A, funext fun k => by rw [mom, h, low_up]⟩
  boost n hn u hu := by
    obtain ⟨A, h⟩ := cov.2 n hn u hu
    exact ⟨A, funext fun k => by rw [mom, h, low_up]⟩
  bounded A := by
    obtain ⟨K, K0, h⟩ := time_le A
    refine ⟨K, K0, fun k hk => ?_⟩
    exact (le_abs_self _).trans (h (up k) ((cone_iff _).mpr (by rwa [low_up])))

end LorentzModel

/-- **T3b.** Only `LorentzCover` is used of the hypotheses. -/
theorem LorentzModel : GoT.Stmt.CalculusLaws → GoT.Stmt.EnergyDense → Ward.GroupFacts → Ward.LorentzCover →
    Ward.LorentzModel :=
  fun _ _ _ cov _ _ b => ⟨LorentzModel.action cov b, fun _ _ => rfl, fun _ _ => rfl⟩
end GoT.WardProof

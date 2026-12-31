import TargetReconstruction.TargetCutoffs.Smeared

/-! # The finite cutoff laws from one step and the wrapped test functions. -/

namespace TargetReconstruction
open Complex Filter Paper
open scoped Topology
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {N : ℕ+} {d : ℝ}

private lemma parTwice (o : Ops V) (v : V) : o.par (o.par v) = v := by
  change (o.rot (-1,-1) * o.rot (-1,-1)) v = v
  rw [← map_mul, show ((-1,-1) : SL2 × SL2) * (-1,-1) = 1 by ext <;> simp, map_one]
  rfl

private def siteMap (F : SiteFields o N) (x : Lattice N) : V →ₗ[ℂ] Observables N where
  toFun v := ⟨F.φ v x, F.tame v x⟩
  map_add' v w := Subtype.ext (congrFun (map_add F.φ v w) x)
  map_smul' r v := Subtype.ext (congrFun (map_smul F.φ r v) x)

private lemma observableSum (F : SiteFields o N) (v : V) (f : Test) :
    F.observable d v f = ∑ x, ((d / N : ℝ) : ℂ)^4 •
      (wrapped d true f (position (d / N) x) • siteMap F x v +
       wrapped d false f (position (d / N) x) • siteMap F x (o.par v)) := by
  apply Subtype.ext
  change F.smeared d v f = (Observables N).val _
  rw [map_sum]
  funext U
  rw [Finset.sum_apply]
  rfl

private def fieldMap (h6 : WrappedLinear) (hd : 0 < d) (F : SiteFields o N) :
    V →ₗ[ℂ] Test →ₗ[ℂ] Observables N where
  toFun v :=
    { toFun := F.observable d v
      map_add' := by
        intro f g
        simp only [observableSum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [(h6 d true _ hd).1, (h6 d false _ hd).1, add_smul, add_smul, ← smul_add]
        rw [add_add_add_comm]
      map_smul' := by
        intro r f
        simp only [RingHom.id_apply, observableSum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [(h6 d true _ hd).2, (h6 d false _ hd).2, mul_smul, mul_smul, ← smul_add, smul_comm] }
  map_add' := by
    intro v w
    apply LinearMap.ext
    intro f
    change F.observable d (v + w) f = F.observable d v f + F.observable d w f
    simp only [observableSum, ← Finset.sum_add_distrib, map_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← smul_add, smul_add (wrapped d true _ _), smul_add (wrapped d false _ _), add_add_add_comm]
  map_smul' := by
    intro r v
    apply LinearMap.ext
    intro f
    change F.observable d (r • v) f = r • F.observable d v f
    simp only [observableSum, Finset.smul_sum, map_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_comm _ r, smul_comm _ r, ← smul_add, smul_comm]

private lemma observableContinuous (h7 : WrappedContinuous) (hd : 0 < d) (F : SiteFields o N)
    (E : Observables N →ₗ[ℂ] ℂ) (v : V) (x y : Observables N) :
    Continuous fun f => E (x * F.observable d v f * y) := by
  simp only [observableSum, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    mul_add, add_mul, map_sum, map_smul, map_add, smul_eq_mul]
  apply continuous_finsetSum
  intro i _
  apply Continuous.add
  · exact continuous_const.mul ((h7 d true _ hd).mul continuous_const)
  · exact continuous_const.mul ((h7 d false _ hd).mul continuous_const)

private lemma smearedParity (F : SiteFields o N) (v : V) (f : Test) (U : GaugeField (N*2)) :
    gluinoParity (F.smeared d v f U) = F.smeared d (o.par v) f U := by
  simp only [SiteFields.smeared, map_sum, map_smul, map_add, ← F.parity]

private lemma observableSeam (h8 : WrappedSeam) (hd : 0 < d) (F : SiteFields o N) (μ : Fin 4) (v : V)
    (f g : Test) (h : ∀ x, g (x + d • EuclideanSpace.single μ 1) = f x) :
    F.observable d v g = F.observable d (o.par v) f := by
  simp only [observableSum, h8 d true _ μ f g hd h, h8 d false _ μ f g hd h, parTwice, Bool.not_true, Bool.not_false]
  exact Finset.sum_congr rfl fun x _ => congrArg _ (add_comm _ _)

private def stepHom (h2 : StepTame) (N : ℕ+) (μ : Fin 4) : Observables N →ₐ[ℂ] Observables N where
  toFun x := ⟨stepObservable μ x.1, h2 N μ x.1 x.2⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (stepGluino μ))
  map_one' := Subtype.ext (funext fun _ => map_one (stepGluino μ))
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (stepGluino μ) _ _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul (stepGluino μ) _ _)
  commutes' r := Subtype.ext (funext fun _ => (stepGluino μ).commutes r)

private lemma observableStep (h2 : StepTame) (h9 : WrappedStep) (hd : 0 < d) (F : SiteFields o N)
    (μ : Fin 4) (v : V) (f g : Test) (h : ∀ y, g (y + (d / N) • EuclideanSpace.single μ 1) = f y) :
    stepHom h2 N μ (F.observable d v f) = F.observable d v g := by
  classical
  apply Subtype.ext
  funext U
  change stepGluino μ (F.smeared d v f (stepLinks μ U)) = F.smeared d v g U
  rw [SiteFields.smeared, SiteFields.smeared, map_sum]
  refine Fintype.sum_equiv (Equiv.addRight (unitStep μ)) _ _ fun x => ?_
  simp only [Equiv.coe_addRight, map_smul, map_add, F.step, h9 N d true μ x f g hd h, h9 N d false μ x f g hd h]
  by_cases hx : AtSeam μ x
  · simp only [if_pos hx, parTwice, Bool.not_true, Bool.not_false]
    rw [add_comm]
  · simp only [if_neg hx]

private def shifts (F : SiteFields o N) (d : ℝ) (E : Observables N →ₗ[ℂ] ℂ) : AddSubmonoid Space where
  carrier := {a | ∃ τ : Observables N →ₐ[ℂ] Observables N, (∀ x, E (τ x) = E x) ∧
    ∀ v (f g : Test), (∀ x, g (x + a) = f x) → τ (F.observable d v f) = F.observable d v g}
  zero_mem' := by
    refine ⟨AlgHom.id _ _, fun _ => rfl, ?_⟩
    intro v f g h
    have e : g = f := by ext x; simpa using h x
    subst g
    rfl
  add_mem' := by
    rintro a b ⟨σ, hσ, s⟩ ⟨τ, hτ, t⟩
    refine ⟨τ.comp σ, fun x => (hτ _).trans (hσ x), ?_⟩
    intro v f g h
    let u : Test := SchwartzMap.compSubConstCLM ℂ a f
    have hu : ∀ x, u (x + a) = f x := by simp [u]
    rw [AlgHom.comp_apply, s v f u hu]
    apply t
    intro x
    simpa [← add_assoc, u] using h (x - a)

private lemma backPeriod (h8 : WrappedSeam) (hd : 0 < d) (F : SiteFields o N) (E : Observables N →ₗ[ℂ] ℂ) (μ : Fin 4) :
    -(d • EuclideanSpace.single μ 1 + d • EuclideanSpace.single μ 1) ∈ shifts F d E := by
  refine ⟨AlgHom.id _ _, fun _ => rfl, ?_⟩
  intro v f g h
  let p : Space := d • EuclideanSpace.single μ 1
  let u : Test := SchwartzMap.compSubConstCLM ℂ p g
  have hu : ∀ x, u (x + p) = g x := by simp [u]
  have hf : ∀ x, f (x + p) = u x := by
    intro x
    change ∀ x, g (x + -(p + p)) = f x at h
    rw [← h, show x + p + -(p + p) = x - p by abel]
    rfl
  change F.observable d v f = _
  rw [observableSeam h8 hd F μ v u f hf, observableSeam h8 hd F μ _ g u hu, parTwice]

private lemma integerSteps (S : AddSubmonoid Space) (u : Space) (hu : u ∈ S)
    (hback : -(N.val • u + N.val • u) ∈ S) (z : ℤ) : z • u ∈ S := by
  have neg : -u ∈ S := by
    have h := S.add_mem (S.nsmul_mem hu (N.val + N.val - 1)) hback
    rw [← add_nsmul, ← sub_eq_add_neg] at h
    convert h using 1
    have hN : 1 ≤ N.val + N.val := by have := N.pos; omega
    rw [sub_nsmul _ hN, one_smul]
    abel
  induction z using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_smul, one_smul]; exact S.add_mem ih hu
  | pred i ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact S.add_mem ih neg

private lemma gridShifts (h1 : StepExpectation) (h2 : StepTame) (h8 : WrappedSeam) (h9 : WrappedStep)
    (hd : 0 < d) (F : SiteFields o N) (β : ℝ) (c : SU2 → ℝ) (E : Observables N →ₗ[ℂ] ℂ)
    (hE : ∀ x, E x = expectation β c x.1) (m : Fin 4 → ℤ) :
    (d / N) • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space) ∈ shifts F d E := by
  let u := fun μ : Fin 4 => (d / N) • (EuclideanSpace.single μ 1 : Space)
  have decomp : (d / N) • (WithLp.toLp 2 fun μ => (m μ : ℝ) : Space) = ∑ μ, m μ • u μ := by
    ext i
    simp only [u, WithLp.ofLp_sum, Finset.sum_apply, ← Int.cast_smul_eq_zsmul ℝ]
    simp [mul_comm]
  rw [decomp]
  apply AddSubmonoid.sum_mem
  intro μ _
  have step : u μ ∈ shifts F d E := by
    refine ⟨stepHom h2 N μ, ?_, observableStep h2 h9 hd F μ⟩
    intro x
    rw [hE, hE]
    exact h1 N β c μ x.1
  have period : N.val • u μ = d • (EuclideanSpace.single μ 1 : Space) := by
    have hN : (N.val : ℝ) ≠ 0 := by positivity
    dsimp [u]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hN]
  apply integerSteps (N := N) _ _ step
  rw [period]
  exact backPeriod h8 hd F E μ

private lemma smearedOdd (F : SiteFields o N) (v : V) (f : Test) (U : GaugeField (N*2)) (hv : o.par v = -v) :
    gluinoParity (F.smeared d v f U) = -F.smeared d v f U := by
  rw [smearedParity, hv]
  simp only [SiteFields.smeared, map_neg, Pi.neg_apply, smul_neg, ← neg_add, Finset.sum_neg_distrib]

/-- The lattice observables satisfy the finite laws whenever their separate word values converge. -/
theorem targetCutoffs_of (h1 : StepExpectation) (h2 : StepTame) (h3 : LinearExpectation) (h4 : EvenCommutes)
    (h5 : OddAnticommutes) (h6 : WrappedLinear) (h7 : WrappedContinuous) (h8 : WrappedSeam) (h9 : WrappedStep) :
    TargetCutoffs := by
  intro V _ _ o d c β N F hd hc hN
  choose E hE using fun n => h3 (N n) (β n) c hc
  let K : Cutoffs V := {
    a := fun n => d / N n
    A := fun n => Observables (N n)
    E := E
    Φ := fun n => fieldMap h6 hd (F n) }
  have value : ∀ n w, K.value n w = (F n).value d (β n) c w :=
    fun n w => ((F n).value_eq d (β n) c (E n) (hE n).1 w).symm
  refine ⟨K, fun _ => rfl, value, ?_⟩
  intro S hS
  refine {
    positive := fun n => div_pos hd (by positivity)
    spacing := hN.const_div_atTop d
    one := fun n => (hE n).2
    even := ?_
    odd := ?_
    seam := fun n => observableSeam h8 hd (F n)
    grid := fun n => gridShifts h1 h2 h8 h9 hd (F n) (β n) c (E n) (hE n).1
    continuous := fun n => observableContinuous h7 hd (F n) (E n)
    limit := ?_ }
  · intro n v w f g hv
    apply Subtype.ext
    funext U
    apply h4 (N n) ((F n).smeared d v f U) ((F n).smeared d w g U)
    rw [smearedParity, hv]
  · intro n v w f g hv hw
    exact Subtype.ext (funext fun U => h5 (N n) _ _ (smearedOdd (d := d) (F n) v f U hv) (smearedOdd (d := d) (F n) w g U hw))
  · intro w hw
    simp_rw [value]
    exact hS w hw

end
end TargetReconstruction

import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Block

/-! # `AuxiliaryPositive` from the nodes of `Statements/AuxiliarySplit.lean`

Only the composition is proved here. Every node is a hypothesis of `fibre_of` and `auxiliaryPositive_of`; the proofs of the nodes are in the other files of this folder, and `Auxiliary/Positive.lean` puts them in. -/

namespace TargetReconstruction.Step05
open Matrix Complex MeasureTheory Paper
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

lemma past_le : pastSites N ≤ halfSites N := Algebra.adjoin_mono fun _ ⟨x,α,a,h,e⟩ => ⟨x,α,a,.inl h,e⟩

lemma heatState_zero {n : Type} [Fintype n] [DecidableEq n] (C Γ H : Matrix n n ℂ) : heatState C Γ H 0 = gaussianOn (((1/2:ℝ):ℂ) • C) := by
  have a : (fun h : ℝ => Real.log (Real.cosh (0*h/2))) = fun _ => 0 := by funext h; simp
  have b : (fun h : ℝ => Real.tanh (0*h/2)) = fun _ => 0 := by funext h; simp
  unfold heatState
  rw [a,b,cfc_const_zero]
  simp
  congr 1
  ext p q; simp

/-- The hypotheses of `HeatFlow` on the matrices hold for the target. -/
lemma spin_facts (N : ℕ+) : onSpin (N:=N) chargeConj * onSpin chargeConj = -1 ∧ (onSpin (N:=N) chargeConj)ᵀ = -onSpin chargeConj ∧
    (onSpin (N:=N) chargeConj).map star = onSpin chargeConj ∧ onSpin (N:=N) gammaFive * onSpin gammaFive = 1 ∧ star (onSpin (N:=N) gammaFive) = onSpin gammaFive ∧
      (onSpin (N:=N) chargeConj * onSpin gammaFive)ᵀ = -(onSpin chargeConj * onSpin gammaFive) := by
  have c : chargeConj * chargeConj = -1 := by
    ext s t; fin_cases s <;> fin_cases t <;> simp [chargeConj,Matrix.mul_apply,Fin.sum_univ_four]
  refine ⟨by rw [spin_mul,c,spin_neg,spin_one],by rw [spin_transpose,charge_skew,spin_neg],by rw [spin_conj,charge_conj],by rw [spin_mul,five_sq,spin_one],five_hermitian,?_⟩
  rw [spin_mul,spin_transpose,transpose_mul,five_transpose,charge_skew,mul_neg,five_charge,spin_neg]

theorem fibre_of (g1 : HeatFlow) (g3 : FlowGram) (l1 : Symmetries) (l2 : SeamMove) (l3 : HeatSplit) (l4 : MassGram) (l5 : BerezinGram) : Fibre := by
  intro N θ hN hθ
  obtain ⟨κ,k0,ber⟩ := l5 N θ hN hθ
  refine ⟨κ,k0,fun u m hu k U x X gl hX => ?_⟩
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := spin_facts N
  have hs : ∀ V : GaugeField N, star (movedWilson V) = movedWilson V := fun V => by
    have d : star (rowSign N) = rowSign N := by
      unfold rowSign
      rw [star_eq_conjTranspose,diagonal_conjTranspose]
      congr 1; funext p; simp only [Pi.star_apply]; split_ifs <;> simp
    unfold movedWilson
    rw [star_mul,star_mul,d,(l1 N V).1,mul_assoc]
  have one : Gram θ (halfSites N) fun _ _ : Fin k => (1 : Grassmann N) :=
    ⟨1,fun _ => 1,fun _ _ => 1,fun _ _ => ⟨one_mem _,by simp [OfParity]⟩,fun _ _ => by simp [hθ.one]⟩
  have start := l4 N θ (1/2) (Fin k) _ hN hθ one
  have flow := g3 (Component N) (Fin k) θ (halfSites N) _ (fun t i j => heatState (onSpin chargeConj) (onSpin gammaFive) (movedWilson (fermionLinks (U i j))) t) hθ.add hθ.smul (l3 N θ k U x hN hθ gl)
    (fun i j φ u => g1 (Component N) _ _ _ a1 a2 a3 a4 (hs _) (l1 N _).2 a5 a6 φ u) (by
      convert start using 3 with i j
      rw [heatState_zero,mul_one]; rfl) u hu
  obtain ⟨r,r0,e⟩ := ber (Fin k) _ X (l4 N θ m (Fin k) _ hN hθ flow) fun i => past_le (hX i)
  refine ⟨r,r0,e ▸ Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_⟩
  exact l2 N u m _ θ hN hθ _ (hX i) _ (hX j)

lemma InPast.sum {k : ℕ} {X : Fin k → GaugeField (N*2) → Grassmann N} (h : ∀ i, InPast (X i)) : InPast fun U => ∑ i, X i U where
  tame := fun r => by
    have t : ∀ i, Tame (X i) := fun i φ => (h i).tame φ
    exact Tame.sum Finset.univ (f := X) t r
  links U U' e := Finset.sum_congr rfl fun i _ => (h i).links U U' e
  gluino U := Subalgebra.sum_mem _ fun i _ => (h i).gluino U

lemma mirror_sum {θ : Grassmann N → Grassmann N} (h : IsMirror θ) {k : ℕ} (X : Fin k → Grassmann N) : θ (∑ i, X i) = ∑ i, θ (X i) := by
  have z : θ 0 = 0 := by simpa using h.smul 0 0
  exact map_sum (AddMonoidHom.mk' θ h.add) X Finset.univ

theorem auxiliaryPositive_of (fib : Fibre) (haar : HaarGram) (tame : TameIntegrand) : AuxiliaryPositive := by
  intro N β c u m hN hc hu θ hθ k X hX
  obtain ⟨κ,k0,fib⟩ := fib N θ hN hθ
  have key : ∀ Z : GaugeField (N*2) → Grassmann N, InPast Z → ∃ r : ℝ, 0 ≤ r ∧ auxIntegral β c u m (fun U => θ (Z (mirrorLinks U)) * Z U) = (κ * r : ℝ) := by
    intro Z hZ
    obtain ⟨me,K,bd⟩ := tame N u m θ hθ Z Z hZ hZ
    obtain ⟨r,r0,e⟩ := haar N β c (fun U => (κ:ℂ)⁻¹ * integrand u m (fun U => θ (Z (mirrorLinks U)) * Z U) U) hc (me.const_mul _)
      ⟨‖(κ:ℂ)⁻¹‖*K,fun U => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bd U) (norm_nonneg _)⟩ (by
        intro k U x a gl
        obtain ⟨r,r0,e⟩ := fib u m hu k U x (fun i => (a i : ℂ) • Z (x i)) gl fun i => Subalgebra.smul_mem _ (hZ.gluino _) _
        refine ⟨r,r0,?_⟩
        have t : ∀ i j, (a i * a j : ℂ) * ((κ:ℂ)⁻¹ * integrand u m (fun U => θ (Z (mirrorLinks U)) * Z U) (U i j)) =
            (κ:ℂ)⁻¹ * integrand u m (fun _ => θ ((a i : ℂ) • Z (x i)) * ((a j : ℂ) • Z (x j))) (U i j) := fun i j => by
          have p := hZ.links (U i j) (x j) fun e he => (gl i j e he).1
          have q := hZ.links (mirrorLinks (U i j)) (x i) fun e he => (gl i j e he).2
          simp only [integrand,p,q,hθ.smul,conj_ofReal,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
          ring
        simp only [t,← Finset.mul_sum]
        rw [e]; push_cast; field_simp [ofReal_ne_zero.mpr k0])
    refine ⟨r,r0,?_⟩
    have i : auxIntegral β c u m (fun U => θ (Z (mirrorLinks U)) * Z U) = κ * ∫ U, (wilsonWeight β c U : ℂ) * ((κ:ℂ)⁻¹ * integrand u m (fun U => θ (Z (mirrorLinks U)) * Z U) U) ∂gaugeMeasure (N*2) := by
      rw [← integral_const_mul]
      unfold auxIntegral
      refine integral_congr_ae (.of_forall fun U => ?_)
      simp only [integrand]
      push_cast; field_simp [ofReal_ne_zero.mpr k0]
    rw [i,e]; push_cast; rfl
  obtain ⟨r,r0,e⟩ := key _ (InPast.sum hX)
  obtain ⟨s,s0,f⟩ := key (fun _ => 1) ⟨fun r => ⟨measurable_const,‖r 1‖,fun _ => le_rfl⟩,fun _ _ _ => rfl,fun _ => one_mem _⟩
  refine ⟨r/s,div_nonneg r0 s0,?_⟩
  have h : (fun U => ∑ i, ∑ j, θ (X i (mirrorLinks U)) * X j U) = fun U => θ (∑ i, X i (mirrorLinks U)) * ∑ j, X j U := by
    funext U; rw [mirror_sum hθ,Finset.sum_mul_sum]
  unfold auxExpectation
  rw [h,e]
  simp only [hθ.one,mul_one] at f
  rw [f]; push_cast
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr k0)

end
end TargetReconstruction.Step05

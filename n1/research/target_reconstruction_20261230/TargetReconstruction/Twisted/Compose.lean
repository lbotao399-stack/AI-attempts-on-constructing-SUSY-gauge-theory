import TargetReconstruction.Statements.AuxiliaryTwistSplit
import TargetReconstruction.Auxiliary.Split
import TargetReconstruction.Auxiliary.Mirror

/-! # `AuxiliaryTwist` from the nodes of `Statements/AuxiliaryTwistSplit.lean`

Only the composition is proved here; every node is a hypothesis. -/

namespace TargetReconstruction.Step05
open Matrix Complex MeasureTheory Paper
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

/-- `u = 0`, `m = 1/2` is the gluino with the mass term only. -/
lemma signedIntegrand_mass (s : Fin 4 → Bool) (U : GaugeField (N*2)) : signedIntegrand 0 (1/2) s U = massIntegral N := by
  have a : (fun h : ℝ => Real.log (Real.cosh (0*h/2))) = fun _ => 0 := by funext h; simp
  have b : (fun h : ℝ => Real.tanh (0*h/2)) = fun _ => 0 := by funext h; simp
  have o : signedOperator 0 (1/2) s (fermionLinks U) = 1 := by
    unfold signedOperator
    rw [b,cfc_const_zero,mul_zero,add_zero]
    ext p q
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,real_smul]
    push_cast; ring
  unfold signedIntegrand signedWeight massIntegral
  rw [o,a,cfc_const_zero]
  simp

theorem signedFibre_of (g1 : HeatFlow) (g3 : FlowGram) (l1 : SignedSymmetries) (l2 : SignedSeamMove) (l3 : SignedHeatSplit) (l4 : MassGram) (l5 : BerezinGram) : SignedFibre := by
  intro N hN
  obtain ⟨θ,hθ⟩ := exists_mirror N
  obtain ⟨κ,k0,ber⟩ := l5 N θ hN hθ
  obtain ⟨a1,a2,a3,a4,a5,a6⟩ := spin_facts N
  have key : ∀ (u m : ℝ) (s : Fin 4 → Bool), 0 ≤ u → ∀ (k : ℕ) (σ : Fin k → Bool) (U : Fin k → Fin k → GaugeField (N*2)) (x : Fin k → GaugeField (N*2)) (a : Fin k → ℝ), Glued U x →
      ∃ r : ℝ, 0 ≤ r ∧ ∑ i, ∑ j, (a i * a j : ℂ) * signedIntegrand u m (Function.update s 3 (σ i == σ j)) (U i j) = (κ * r : ℝ) := by
    intro u m s hu k σ U x a gl
    have one : Gram θ (halfSites N) fun _ _ : Fin k => (1 : Grassmann N) :=
      ⟨1,fun _ => 1,fun _ _ => 1,fun _ _ => ⟨one_mem _,by simp [OfParity]⟩,fun _ _ => by simp [hθ.one]⟩
    have start := l4 N θ (1/2) (Fin k) _ hN hθ one
    have flow := g3 (Component N) (Fin k) θ (halfSites N) _ (fun t i j => heatState (onSpin chargeConj) (onSpin gammaFive) (signedMoved (Function.update s 3 (σ i == σ j)) (fermionLinks (U i j))) t)
      hθ.add hθ.smul (l3 N θ s k σ U x hN hθ gl)
      (fun i j φ u => g1 (Component N) _ _ _ a1 a2 a3 a4 (l1 N _ _).1 (l1 N _ _).2 a5 a6 φ u) (by
        convert start using 3 with i j
        rw [heatState_zero,mul_one]; rfl) u hu
    obtain ⟨r,r0,e⟩ := ber (Fin k) _ (fun i => (a i : ℂ) • 1) (l4 N θ m (Fin k) _ hN hθ flow) fun i => Subalgebra.smul_mem _ (one_mem _) _
    refine ⟨r,r0,e ▸ Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_⟩
    unfold signedIntegrand
    rw [l2 N u m _ _ hN]
    simp only [hθ.smul,hθ.one,conj_ofReal,mul_smul_comm,map_smul,smul_eq_mul,mul_one]
    ring
  -- the constant of `massIntegral`
  obtain ⟨ρ,ρ0,hρ⟩ := key 0 (1/2) (fun _ => true) le_rfl 1 (fun _ => true) (fun _ _ => fun _ => 1) (fun _ => fun _ => 1) (fun _ => 1) (by
    intro i j e _
    refine ⟨rfl,?_⟩
    unfold mirrorLinks; split_ifs <;> simp)
  simp only [Finset.univ_unique,Finset.sum_singleton,signedIntegrand_mass,ofReal_one,mul_one,one_mul] at hρ
  have ρ1 : ρ ≠ 0 := fun h => mass_ne (N:=N) (by rw [hρ,h]; simp)
  intro u m s hu k σ U x a gl
  obtain ⟨r,r0,e⟩ := key u m s hu k σ U x a gl
  refine ⟨r/ρ,div_nonneg r0 ρ0,?_⟩
  simp only [← mul_div_assoc,← Finset.sum_div]
  rw [e,hρ]; push_cast
  exact mul_div_mul_left _ _ (ofReal_ne_zero.mpr k0)

/-- The links that change do not reach the gluino. -/
lemma fermionLinks_flip (U : GaugeField (N*2)) : fermionLinks (flipLinks U) = fermionLinks U := by
  have odd : ∀ (x : Lattice N) (i : Fin 4), fineSite x i ≠ 0 := by
    intro x i h
    unfold fineSite at h
    rw [ZMod.natCast_eq_zero_iff] at h
    have : (N*2 : ℕ+).val = N.val*2 := rfl
    rw [this] at h
    have := (Dvd.intro_left _ rfl : 2 ∣ N.val*2).trans h
    omega
  funext ⟨x,i⟩
  have a : flipLinks U (fineSite x,i) = U (fineSite x,i) := by
    unfold flipLinks
    exact if_neg fun h => odd x 3 h.2.2
  have b : flipLinks U (fineSite x+unitStep i,i) = U (fineSite x+unitStep i,i) := by
    unfold flipLinks
    refine if_neg fun h => odd x 3 ?_
    have h1 : i = 1 := h.1
    have h2 := h.2.2
    subst h1
    change fineSite x 3 + (unitStep (1 : Fin 4) : Paper.Lattice (N*2)) 3 = 0 at h2
    have z : (unitStep (1 : Fin 4) : Paper.Lattice (N*2)) 3 = 0 := by simp [unitStep]; rfl
    rwa [z,add_zero] at h2
  simp only [fermionLinks,a,b]

/-- One reflection: the axis 3 becomes antiperiodic, and the flux disappears. -/
theorem step (fib : SignedFibre) (tame : SignedTame) (haar : HaarTwist) (hN : Even N.val) (b : Bool) (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) (s : Fin 4 → Bool) (hc : IsCutoff c) (hu : 0 ≤ u) :
    |(signedIntegral N b β c u m (Function.update s 3 false) / massIntegral N).re| ≤ (signedIntegral N false β c u m (Function.update s 3 true) / massIntegral N).re := by
  have h := haar N b β c (fun t U => signedIntegrand u m (Function.update s 3 t) U / massIntegral N) hc (fun t => (tame N u m _).1.div_const _)
    (fun t => by
      obtain ⟨K,hK⟩ := (tame N u m (Function.update s 3 t)).2
      exact ⟨K/‖massIntegral N‖,fun U => by rw [norm_div]; exact div_le_div_of_nonneg_right (hK U) (norm_nonneg _)⟩)
    (fun t U => by simp only [signedIntegrand,fermionLinks_flip]) (fun k σ U x a gl => fib N hN u m s hu k σ U x a gl)
  have e : ∀ (b t), ∫ U : GaugeField (N*2), (boxWeight b β c U : ℂ) * (signedIntegrand u m (Function.update s 3 t) U / massIntegral N) ∂gaugeMeasure (N*2) =
      signedIntegral N b β c u m (Function.update s 3 t) / massIntegral N := fun b t => by
    unfold signedIntegral
    rw [← integral_div]
    simp only [mul_div_assoc]
  have w : ∀ U : GaugeField (N*2), wilsonWeight β c U = boxWeight false β c U := fun U => by simp [boxWeight]
  simp only [w,e] at h
  exact h

/-- The antiperiodic integral of Step 5. -/
lemma signed_true (β : ℝ) (c : SU2 → ℝ) (u m : ℝ) : signedIntegral N false β c u m (fun _ => true) = auxIntegral (N:=N) β c u m fun _ => 1 := by
  unfold signedIntegral auxIntegral
  refine integral_congr_ae (.of_forall fun U => ?_)
  have h : ∀ V : GaugeField N, signedHermitian (fun _ => true) V = hermitianWilson (seam N) V := fun V => by simp only [signedHermitian,signedHopping,hermitianWilson,wilson,if_true]
  simp only [boxWeight,signedIntegrand,signedWeight,signedOperator,auxWeight,auxOperator,h,mul_one]
  push_cast; simp [mul_assoc]

theorem auxiliaryTwist_of (fib : SignedFibre) (tame : SignedTame) (haar : HaarTwist) (swap : SwapSigned) (flux : SwapFlux) : AuxiliaryTwist := by
  intro N c β u m hN hc hu
  have st := fun b s => step fib tame haar hN b β c u m s hc hu
  have up : ∀ s, (signedIntegral N false β c u m (Function.update s 3 false) / massIntegral N).re ≤ (signedIntegral N false β c u m (Function.update s 3 true) / massIntegral N).re :=
    fun s => (le_abs_self _).trans (st false s)
  have h0 := st true fun _ => false
  have h1 := up ![true,false,false,true]
  have h2 := up ![true,true,false,true]
  have h3 := up ![true,true,true,true]
  have w1 := swap N β c u m ![true,false,false,false] 0 3 hc
  have w2 := swap N β c u m ![true,true,false,false] 1 3 hc
  have w3 := swap N β c u m ![true,true,true,false] 2 3 hc
  have e0 : Function.update (fun _ : Fin 4 => false) 3 false = fun _ => false := by decide
  have e1 : Function.update (fun _ : Fin 4 => false) 3 true = ![true,false,false,false] ∘ Equiv.swap (0:Fin 4) 3 := by decide
  have f1 : Function.update ![true,false,false,true] 3 false = ![true,false,false,false] := by decide
  have e2 : Function.update ![true,false,false,true] 3 true = ![true,true,false,false] ∘ Equiv.swap (1:Fin 4) 3 := by decide
  have f2 : Function.update ![true,true,false,true] 3 false = ![true,true,false,false] := by decide
  have e3 : Function.update ![true,true,false,true] 3 true = ![true,true,true,false] ∘ Equiv.swap (2:Fin 4) 3 := by decide
  have f3 : Function.update ![true,true,true,true] 3 false = ![true,true,true,false] := by decide
  have e4 : Function.update ![true,true,true,true] 3 true = fun _ => true := by decide
  rw [e0,e1,w1] at h0; rw [f1,e2,w2] at h1; rw [f2,e3,w3] at h2; rw [f3,e4,signed_true] at h3
  unfold auxiliaryP auxiliaryA
  rw [flux N β c u m hc]
  exact h0.trans (h1.trans (h2.trans h3))

end
end TargetReconstruction.Step05

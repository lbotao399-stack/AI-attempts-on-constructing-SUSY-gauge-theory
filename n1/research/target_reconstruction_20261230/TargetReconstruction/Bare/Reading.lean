import TargetReconstruction.Bare.Nodes
import TargetReconstruction.TargetCutoffs.Step
import TargetReconstruction.TargetLabels.Wightman

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

namespace BareReading

variable {N : ℕ+}

lemma spinParity : liftSpin (-1) (-1) = -1 := by
  change spin (-1) (-1) = -1
  rw [spin_conj isConj_neg_one, spinor_neg_one]

lemma targetParity (u : Paper.Field → ℂ) :
    labelTurn (-1) (-1) 1 u = targetOps.par u := by
  rw [label_sum, label_sum targetOps.par]
  refine Finset.sum_congr rfl fun l _ => congrArg (u l • ·) ?_
  cases l with
  | bilinear r =>
    rw [par_bilinear forTarget]
    simp [labelTurn, Fintype.linearCombination_apply, Pi.single_apply]
  | strength ρ σ α =>
    rw [par_strength forTarget]
    simp [labelTurn, Fintype.linearCombination_apply, Pi.single_apply, spinParity,
      Matrix.one_apply, mul_ite, ite_smul]

lemma symmetric_zero {Z : Matrix Paper.Field Paper.Field ℂ}
    (hz : ∀ ρ σ α k, Z (.strength ρ σ α) k = -Z (.strength σ ρ α) k)
    (F : SiteFields targetOps N) (hF : F.IsTarget LinearMap.id Z)
    (u : Paper.Field → ℂ) (hu : u ∈ symmetricLabels) : F.φ u = 0 := by
  have h : F.φ u = -F.φ u := by
    funext x U
    have e (l : Paper.Field) : F.φ (Pi.single l 1) x U = ∑ k, Z l k • latticeField x U k :=
      hF l x U
    rw [label_sum, field_sum]
    simp only [Finset.sum_apply, Pi.neg_apply, Pi.smul_apply, hu.1, zero_smul,
      Finset.sum_const_zero, zero_add, e, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
      Finset.sum_congr rfl fun α _ => ?_
    rw [hu.2 σ ρ α]
    simp only [hz σ ρ α, neg_smul, Finset.sum_neg_distrib, smul_neg]
  exact (smul_eq_zero.mp (show (2 : ℂ) • F.φ u = 0 by
    rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left two_ne_zero

end BareReading

theorem targetReading : TargetReading := by
  intro N Z blocks hz
  obtain ⟨F, hF⟩ := targetSiteFields targetOps forTarget N Z blocks
  refine ⟨F.φ, hF, BareReading.symmetric_zero hz F hF, F.tame, ?_⟩
  intro u x U
  rw [BareReading.targetParity]
  exact ⟨F.parity u x U, fun μ => F.step μ u x U⟩

namespace BareReading

variable {N : ℕ+}

lemma tame (x : Lattice N) (v : Bare) : Tame (fun U => bareField x U v) := by
  refine Algebra.adjoin_induction (R := ℂ) (s := letters)
    (p := fun f _ => Tame (fun U => seenGluinos x (f (seenLinks x U)))) ?_ ?_ ?_ ?_ v.property
  · rintro f (⟨e, rfl⟩ | ⟨q, rfl⟩)
    · let c := fun U : GaugeField (N*2) => (seenLinks x U e.1).val e.2.1 e.2.2
      have h : Continuous (fun U : GaugeField (N*2) => seenLinks x U e.1) := continuous_apply _
      have hc : Continuous c := (continuous_subtype_val.comp h).matrix_elem _ _
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
      change Tame (fun U => seenGluinos x (algebraMap ℂ Gluinos (c U)))
      simp only [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact Tame.smul hc.measurable ⟨C, fun U => hC U (Set.mem_univ _)⟩ (tame_const _)
    · exact tame_const _
  · intro r
    exact tame_const (seenGluinos x (algebraMap ℂ Gluinos r))
  · intro a b _ _ ha hb
    simp only [Pi.add_apply, map_add]
    exact ha.add hb
  · intro a b _ _ ha hb
    simp only [Pi.mul_apply, map_mul]
    exact Tame.mul (n := Component N) ha hb

lemma changeSign (q : Point × Fin 4 × Fin 3) :
    turnGluinos 1 (liftSpin (-1) (-1)) (bareGluino q) = -bareGluino q := by
  simp [turnGluinos, spinParity, bareGluino, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, Matrix.one_apply, ite_smul]

lemma hom_ext {f g : Gluinos →ₐ[ℂ] Grassmann N}
    (h : ∀ q, f (bareGluino q) = g (bareGluino q)) : f = g := by
  apply ExteriorAlgebra.hom_ext
  apply Finsupp.basisSingleOne.ext
  exact h

lemma parity (x : Lattice N) (U : GaugeField (N*2)) (v v' : Bare)
    (hv : BareTurned (-1) (-1) v v') :
    bareField x U v' = gluinoParity (bareField x U v) := by
  have h1 : Turns (-1) (-1) ((1 : Matrix (Fin 4) (Fin 4) ℤ).map Int.cast) := by
    have he : (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [he]
    intro y; simp
  have hp (W : Links) : PulledBack 1 W W := by
    intro y i l
    by_cases h : l = i
    · subst l
      have hy : aboutOne 1 y = y := by funext j; simp [aboutOne]
      simp [hy]
    · simp [h]
  have e : (seenGluinos x).comp (turnGluinos 1 (liftSpin (-1) (-1))) =
      gluinoParity.comp (seenGluinos x) := by
    apply hom_ext
    intro q
    rw [AlgHom.comp_apply, changeSign, map_neg, AlgHom.comp_apply]
    simp [bareGluino, seenGluinos, gluinoParity, ExteriorAlgebra.map_apply_ι]
  unfold bareField
  rw [hv 1 h1 _ _ (hp _)]
  exact DFunLike.congr_fun e _


-- The endpoint N/2 belongs to the window, including for even periods.
lemma rep_step {n : ℕ} [NeZero n] (u : ZMod n) :
    (u + 1).valMinAbs = u.valMinAbs + 1 - (if u = ((n / 2 : ℕ) : ZMod n) then (n : ℤ) else 0) := by
  have hn := NeZero.pos n
  have hr := u.valMinAbs_mem_Ioc
  have he : u = ((n / 2 : ℕ) : ZMod n) ↔ u.valMinAbs = ((n / 2 : ℕ) : ℤ) := by
    rw [ZMod.valMinAbs_spec, Int.cast_natCast, Set.mem_Ioc]
    exact (and_iff_left (by omega)).symm
  rw [ZMod.valMinAbs_spec, Set.mem_Ioc]
  rw [Set.mem_Ioc] at hr
  simp only [he]
  split_ifs <;> refine ⟨by simp, by omega⟩

lemma sign_succ (k : ℤ) : (-1 : ℂ) ^ (k + 1).natAbs = -((-1 : ℂ) ^ k.natAbs) := by
  by_cases hk : 0 ≤ k
  · rw [show (k + 1).natAbs = k.natAbs + 1 by omega, pow_succ, mul_neg_one]
  · rw [show k.natAbs = (k + 1).natAbs + 1 by omega, pow_succ, mul_neg_one, neg_neg]

lemma sign_add (N : ℕ+) (t : ℤ) :
    seamSign N (t + 1) = seamSign N t *
      (if (t : ZMod N.val) = ((N.val / 2 : ℕ) : ZMod N.val) then -1 else 1) := by
  unfold seamSign
  rw [Int.cast_add, Int.cast_one, rep_step]
  split_ifs
  · rw [show t + 1 - ((t : ZMod N.val).valMinAbs + 1 - N.val) =
        t - (t : ZMod N.val).valMinAbs + 1 * (N.val : ℤ) by ring,
      Int.add_mul_ediv_right _ _ (by positivity), sign_succ, mul_neg_one]
  · rw [sub_zero, add_sub_add_right_eq_sub, mul_one]

lemma sign_period (N : ℕ+) (t : ℤ) : seamSign N t = -seamSign N (t - N.val) := by
  unfold seamSign
  rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, sub_zero]
  conv_lhs =>
    rw [show t - (t : ZMod N.val).valMinAbs =
      t - N.val - (t : ZMod N.val).valMinAbs + 1 * (N.val : ℤ) by ring,
      Int.add_mul_ediv_right _ _ (by positivity), sign_succ]

def offset (x : Lattice N) (z : Point) : Lattice N := fun i => x i + (z i : ZMod N.val)
def signs (x : Lattice N) (z : Point) : ℂ := ∏ i, seamSign N ((x i).valMinAbs + z i)

open Classical in
lemma signs_step (x : Lattice N) (z : Point) (μ : Fin 4) :
    signs x z * (if AtSeam μ (offset x z) then -1 else 1) =
      if AtSeam μ x then -signs (x + unitStep μ) z else signs (x + unitStep μ) z := by
  let f := fun (y : Lattice N) (i : Fin 4) => seamSign N ((y i).valMinAbs + z i)
  have decomp (y : Lattice N) : signs y z = f y μ * ∏ i ∈ Finset.univ.erase μ, f y i :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ μ)).symm
  have rest : ∏ i ∈ Finset.univ.erase μ, f (x + unitStep μ) i =
      ∏ i ∈ Finset.univ.erase μ, f x i := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [f, unitStep, (Finset.mem_erase.mp hi).1]
  have shift := sign_add N ((x μ).valMinAbs + z μ)
  rw [Int.cast_add, ZMod.coe_valMinAbs] at shift
  rw [decomp, decomp (x + unitStep μ), rest, mul_right_comm]
  have hs : f x μ * (if AtSeam μ (offset x z) then -1 else 1) =
      seamSign N ((x μ).valMinAbs + z μ + 1) := by
    rw [shift]
    unfold AtSeam offset f
    split_ifs <;> rfl
  rw [hs]
  simp only [AtSeam, f, Pi.add_apply, unitStep, Pi.single_eq_same, rep_step]
  split_ifs
  · rw [← neg_mul, sign_period N ((x μ).valMinAbs + z μ + 1)]
    rw [show (x μ).valMinAbs + z μ + 1 - N.val = (x μ).valMinAbs + 1 - N.val + z μ by ring]
  · rw [sub_zero, add_right_comm]

lemma links_step (x : Lattice N) (μ : Fin 4) (U : GaugeField (N*2)) :
    seenLinks x (stepLinks μ U) = seenLinks (x + unitStep μ) U := by
  funext e
  unfold seenLinks stepLinks
  congr 2
  funext i
  change ((2 * (x i).valMinAbs + e.1 i : ℤ) : ZMod (N*2 : ℕ+).val) +
    (unitStep μ : Paper.Lattice (N*2)) i + (unitStep μ : Paper.Lattice (N*2)) i =
    ((2 * (x i + (unitStep μ : Lattice N) i).valMinAbs + e.1 i : ℤ) : ZMod (N*2 : ℕ+).val)
  by_cases h : i = μ
  · subst i
    simp only [unitStep, Pi.single_eq_same, rep_step]
    have hN : (2 : ZMod (N*2 : ℕ+).val) * (N.val : ZMod (N*2 : ℕ+).val) = 0 := by
      rw [mul_comm (2 : ZMod (N*2 : ℕ+).val)]
      have h := ZMod.natCast_self (N.val * 2)
      rw [Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    split_ifs
    · simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, Int.cast_one]
      linear_combination hN
    · simp only [sub_zero, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
      ring
  · simp only [unitStep, Pi.single_eq_of_ne h, add_zero (x i)]
    exact (congrArg (· + 0) (add_zero _)).trans (add_zero _)

open Classical in
lemma gluino_step (μ : Fin 4) (p : Component N) :
    stepGluino μ (gluino p) =
      (if AtSeam μ p.1 then (-1 : ℂ) else 1) • gluino (p.1 + unitStep μ, p.2) := by
  unfold stepGluino gluino
  rw [ExteriorAlgebra.map_apply_ι, ← map_smul]
  congr 1
  funext q
  change (if AtSeam μ (q.1 - unitStep μ) then (-1 : ℂ) else 1) *
    (Pi.single p 1 : Component N → ℂ) (q.1 - unitStep μ, q.2) =
    (if AtSeam μ p.1 then (-1 : ℂ) else 1) *
      (Pi.single (p.1 + unitStep μ, p.2) 1 : Component N → ℂ) q
  by_cases h : q = (p.1 + unitStep μ, p.2)
  · subst q; simp
  · have hn : (q.1 - unitStep μ, q.2) ≠ p := by
      intro e
      exact h (by rw [← e, sub_add_cancel])
    rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne h, mul_zero, mul_zero]

lemma seen (x : Lattice N) (q : Point × Fin 4 × Fin 3) :
    seenGluinos x (bareGluino q) = signs x q.1 • gluino (offset x q.1, q.2) := by
  simp only [seenGluinos, bareGluino, ExteriorAlgebra.map_apply_ι,
    Finsupp.linearCombination_single, one_smul, map_smul]
  rfl

open Classical in
lemma step_generator (x : Lattice N) (μ : Fin 4) (q : Point × Fin 4 × Fin 3) :
    stepGluino μ (seenGluinos x (bareGluino q)) =
      if AtSeam μ x then -seenGluinos (x + unitStep μ) (bareGluino q)
      else seenGluinos (x + unitStep μ) (bareGluino q) := by
  have e : offset x q.1 + unitStep μ = offset (x + unitStep μ) q.1 := by
    funext i
    simp only [offset, Pi.add_apply, add_right_comm]
  rw [seen, map_smul, gluino_step, smul_smul]
  change (signs x q.1 * (if AtSeam μ (offset x q.1) then -1 else 1)) •
    gluino (offset x q.1 + unitStep μ, q.2) = _
  rw [signs_step, e, seen]
  split <;> simp

open Classical in
lemma step (x : Lattice N) (U : GaugeField (N*2)) (v v' : Bare)
    (hv : BareTurned (-1) (-1) v v') (μ : Fin 4) :
    stepGluino μ (bareField x (stepLinks μ U) v) =
      bareField (x + unitStep μ) U (if AtSeam μ x then v' else v) := by
  by_cases h : AtSeam μ x
  · have e : (stepGluino μ).comp (seenGluinos x) =
        gluinoParity.comp (seenGluinos (x + unitStep μ)) := by
      apply hom_ext
      intro q
      rw [AlgHom.comp_apply, step_generator, if_pos h, AlgHom.comp_apply]
      simp [bareGluino, seenGluinos, gluinoParity, ExteriorAlgebra.map_apply_ι]
    rw [if_pos h, parity _ _ _ _ hv]
    unfold bareField
    rw [links_step]
    exact DFunLike.congr_fun e _
  · have e : (stepGluino μ).comp (seenGluinos x) = seenGluinos (x + unitStep μ) := by
      apply hom_ext
      intro q
      rw [AlgHom.comp_apply, step_generator, if_neg h]
    rw [if_neg h]
    unfold bareField
    rw [links_step]
    exact DFunLike.congr_fun e _

end BareReading

theorem bareReading : BareReading := by
  intro N x
  refine ⟨?_, BareReading.tame x, fun v v' U hv =>
    ⟨BareReading.parity x U v v' hv, BareReading.step x U v v' hv⟩⟩
  intro U
  refine ⟨{ toFun := bareField x U
            map_add' := ?_
            map_smul' := ?_ }, fun v => rfl⟩
  · intro v w
    exact map_add (seenGluinos x) (v.val (seenLinks x U)) (w.val (seenLinks x U))
  · intro r v
    exact map_smul (seenGluinos x) r (v.val (seenLinks x U))

end
end TargetReconstruction


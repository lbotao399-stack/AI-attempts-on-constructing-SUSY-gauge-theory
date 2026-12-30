import GoT.Proof.FieldTranslation
import GoT.Stmt.ExpansionCompatible
import GoT.Stmt.VacuumValue
import WardDag.RadialRules
import WardLib.Radial

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace

open Complex Matrix Filter Topology MeasureTheory

namespace GoT

namespace WardProof.RadialRules

open Theory Spread Radial

variable {T : Theory}

theorem P_on (P : T.Probe) {z z' : ℂ} {Z Z' : T.L} (a : z = z') (b : Z = Z') : P.on z Z = P.on z' Z' := by rw [a, b]

/-- The product rule in all directions, for a family `d` of graded derivations that rotates into itself. -/
theorem product (SF : Stmt.StaticField) (RC : Stmt.RotationCovariance) (h : Core T) {vev : T.L →ₗ[ℂ] ℂ}
    (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
    (hr : ∀ g V, vev (T.rot g V) = vev V) {ι : Type*} [Fintype ι] {N M n m : ℕ} (S : T.ShortDistance N M)
    (hn : n + 2 ≤ N) (hm : m + 2 ≤ M) (d : ι → Module.End ℂ T.L) (p : Module.End ℂ T.L)
    (vd : ∀ i V, vev (d i V) = 0) (pr : ∀ g V, p (T.rot g V) = T.rot g (p V))
    (pd : ∀ k, ∀ V ∈ T.dim k, p V ∈ T.dim k) (dd : ∀ i k, ∀ V ∈ T.dim k, d i V ∈ T.dim (k + 2)) (A : ℝ)
    (cj : ∀ g : SL2 × SL2, g.1.1 ∈ unitary M2 → g.2.1 ∈ unitary M2 → ∀ α, ∃ a : ι → ℂ, (∀ i, ‖a i‖ ≤ A) ∧
      ∀ X, d α (T.rot g X) = T.rot g (∑ i, a i • d i X))
    (Qs : ι → Module.End ℂ T.U.smooth) (q0 : ∀ i, Qs i T.Ω = 0)
    (q1 : ∀ i (v : T.U.smooth), ⟪(T.Ω : T.H), (Qs i v : T.H)⟫_ℂ = 0)
    (var : ∀ i V (f : Test), Qs i * T.field V f - T.field (p V) f * Qs i = T.field (d i V) f)
    (neg : ∀ i, ∀ V ∈ T.dim n, ∀ W ∈ T.dim m, T.Negligible fun x y =>
      d i (S.D x y V W) - S.D x y (d i V) W - S.D x y (p V) (d i W))
    {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (α : ι) :
    T.Small (fun s w => -S.cAt (d α V) W s w - S.cAt (p V) (d α W) s w)
      fun s w => d α (S.dAt V W s w) - S.dAt (d α V) W s w - S.dAt (p V) (d α W) s w := by
  intro P
  have n0 : n ≤ N := by omega
  have m0 : m ≤ M := by omega
  have up {k l : ℕ} (hk : k ≤ l) {V} (hV : V ∈ T.dim k) := h.dim_mono hk hV
  let c' (s : ℝ) := S.c ((s / 2) • e₁) (-((s / 2) • e₁))
  let D' (s : ℝ) := S.D ((s / 2) • e₁) (-((s / 2) • e₁))
  let z : ι → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := fun i s =>
    -((c' s).comp (d i)) - ((c' s).compl₂ (d i)).comp p
  let Z : ι → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L := fun i s =>
    (D' s).compr₂ (d i) - (D' s).comp (d i) - ((D' s).compl₂ (d i)).comp p
  have zv (i s V W) : z i s V W = -c' s (d i V) W - c' s (p V) (d i W) := by simp [z]
  have Zv (i s V W) : Z i s V W = d i (D' s V W) - D' s (d i V) W - D' s (p V) (d i W) := by simp [Z]
  have hZ (i s) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) : Z i s V W ∈ T.dim (S.order + 2) := by
    rw [Zv]
    refine sub_mem (sub_mem (dd _ _ _ (S.D_mem _ _ _ (up n0 hV) _ (up m0 hW)))
      (up (by omega) (S.D_mem _ _ _ (up hn (dd _ _ _ hV)) _ (up m0 hW))))
      (up (by omega) (S.D_mem _ _ _ (up n0 (pd _ _ hV)) _ (up hm (dd _ _ _ hW))))
  have H (i) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) :
      Sm1 T vev (fun s => z i s V W) fun s => Z i s V W := by
    refine ⟨?_, fun ℓ l0 => ?_⟩
    · obtain ⟨C, δ, r, d0, r0, hC⟩ := vac_two h hv S S (up hn (dd i _ _ hV)) (up m0 hW) (up n0 (pd _ _ hV))
        (up hm (dd i _ _ hW)) 1 (by simp) (two_rule (Qs i) (d i) p (q0 i) (q1 i) (var i) V W)
      refine ⟨C, δ, r, d0, r0, fun s s0 sr => ?_⟩
      have := hC s s0 sr
      rw [← norm_neg] at this
      refine (le_of_eq ?_).trans this
      congr 1
      simp only [zv, Zv, map_sub, vd, Theory.ShortDistance.cAt, Theory.ShortDistance.dAt, c', D']
      ring
    · have := pow_of_negligible (neg i V hV W hW) ℓ l0
      simpa only [Zv] using this
  obtain ⟨C, δ, r, d0, r0, hC⟩ := spread SF RC h hv hr z Z hZ H hV hW A P
  refine ⟨C, δ, r, d0, r0, fun s s0 sr w hw => ?_⟩
  obtain ⟨g, h1, h2, hg⟩ := turn hw
  obtain ⟨a, ha, ca⟩ := cj g h1 h2 α
  refine (le_of_eq (congrArg norm (P_on P ?_ ?_))).trans (hC s s0 sr g h1 h2 a ha)
  all_goals
    have cd (X : T.L) : T.rot g⁻¹ (d α X) = ∑ i, a i • d i (T.rot g⁻¹ X) := by
      have := congrArg (T.rot g⁻¹) (ca (T.rot g⁻¹ X))
      rwa [rot_inv, inv_rot] at this
  · dsimp only
    rw [(at_cov h S h1 h2 hg (up hn (dd α _ _ hV)) (up m0 hW) s).1,
      (at_cov h S h1 h2 hg (up n0 (pd _ _ hV)) (up hm (dd α _ _ hW)) s).1, cd, cd, ← pr]
    simp only [zv, Theory.ShortDistance.cAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib, c']
  · dsimp only
    rw [(at_cov h S h1 h2 hg (up hn (dd α _ _ hV)) (up m0 hW) s).2,
      (at_cov h S h1 h2 hg (up n0 (pd _ _ hV)) (up hm (dd α _ _ hW)) s).2, cd, cd, ← pr,
      (at_cov h S h1 h2 hg (up n0 hV) (up m0 hW) s).2, ca, ← map_sub, ← map_sub]
    congr 1
    simp only [Zv, Theory.ShortDistance.dAt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_sub, Finset.sum_sub_distrib, D']

theorem compare (EC : Stmt.ExpansionCompatible) (SF : Stmt.StaticField) (RC : Stmt.RotationCovariance) (h : Core T)
    {vev : T.L →ₗ[ℂ] ℂ}
    (hv : ∀ V (h : Test), ⟪(T.Ω : T.H), (T.field V h T.Ω : T.H)⟫_ℂ = vev V * ∫ x, h x)
    (hr : ∀ g V, vev (T.rot g V) = vev V) {N M n m : ℕ} (S : T.ShortDistance N M)
    (hn : n ≤ N) (hm : m ≤ M) {V W : T.L} (hV : V ∈ T.dim n) (hW : W ∈ T.dim m) (S' : T.ShortDistance n m) :
    T.Small (fun s w => S.cAt V W s w - S'.cAt V W s w) fun s w => S.dAt V W s w - S'.dAt V W s w := by
  intro P
  let z : Unit → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] ℂ := fun _ s =>
    S.c ((s / 2) • e₁) (-((s / 2) • e₁)) - S'.c ((s / 2) • e₁) (-((s / 2) • e₁))
  let Z : Unit → ℝ → T.L →ₗ[ℂ] T.L →ₗ[ℂ] T.L := fun _ s =>
    S.D ((s / 2) • e₁) (-((s / 2) • e₁)) - S'.D ((s / 2) • e₁) (-((s / 2) • e₁))
  have hZ (i : Unit) (s) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) : Z i s V W ∈ T.dim (max S.order S'.order) :=
    sub_mem (h.dim_mono (le_max_left _ _) (S.D_mem _ _ _ (h.dim_mono hn hV) _ (h.dim_mono hm hW)))
      (h.dim_mono (le_max_right _ _) (S'.D_mem _ _ _ hV _ hW))
  have H (i : Unit) (V) (hV : V ∈ T.dim n) (W) (hW : W ∈ T.dim m) :
      Sm1 T vev (fun s => z i s V W) fun s => Z i s V W := by
    refine ⟨?_, fun ℓ l0 => ?_⟩
    · have := vac_two h hv (res h S hn hm) S' hV hW hV hW (-1) (by simp) (fun f g => by ring)
      convert this using 2 with s
      simp only [z, Z, LinearMap.sub_apply, map_sub, Theory.ShortDistance.cAt, Theory.ShortDistance.dAt, res]
      ring
    · exact pow_of_negligible ((EC T h n m V hV W hW (res h S hn hm)).1 S') ℓ l0
  obtain ⟨C, δ, r, d0, r0, hC⟩ := spread SF RC h hv hr z Z hZ H hV hW 1 P
  refine ⟨C, δ, r, d0, r0, fun s s0 sr w hw => ?_⟩
  obtain ⟨g, h1, h2, hg⟩ := turn hw
  refine (le_of_eq (congrArg norm (P_on P ?_ ?_))).trans (hC s s0 sr g h1 h2 (fun _ => 1) (by simp))
  · dsimp only
    rw [(at_cov h S h1 h2 hg (h.dim_mono hn hV) (h.dim_mono hm hW) s).1, (at_cov h S' h1 h2 hg hV hW s).1]
    simp [z, Theory.ShortDistance.cAt]
  · dsimp only
    rw [(at_cov h S h1 h2 hg (h.dim_mono hn hV) (h.dim_mono hm hW) s).2, (at_cov h S' h1 h2 hg hV hW s).2]
    simp [Z, Theory.ShortDistance.dAt]

theorem par_comm (g : SL2 × SL2) (V : T.L) : T.par (T.rot g V) = T.rot g (T.par V) := by
  have c : ((-1, -1) : SL2 × SL2) * g = g * (-1, -1) := by
    ext1 <;> simp
  simp only [Theory.par, ← Module.End.mul_apply, ← map_mul, c]

theorem inv_inv_fst (g : SL2 × SL2) (X : T.L) : T.rot (g.1⁻¹, g.2⁻¹) (T.rot g X) = X := inv_rot g X

set_option maxHeartbeats 1600000 in
theorem tm_orth (μ ν : Fin 4) :
    ∑ α, ∑ α', (1 / 2 : ℂ) * star (tm μ α α') * tm ν α α' = if ν = μ then 1 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [tm, pauli, Fin.sum_univ_two] <;>
    first | (norm_num; done) | linear_combination -I_sq

/-- The inverse of the spin frame. -/
theorem der_dd (μ : Fin 4) (X : T.L) :
    T.der μ X = ∑ α, ∑ α', ((1 / 2 : ℂ) * star (tm μ α α')) • T.dd α α' X := by
  have e : T.der μ X = ∑ ν, (∑ α, ∑ α', (1 / 2 : ℂ) * star (tm μ α α') * tm ν α α') • T.der ν X := by
    simp only [tm_orth, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [e]
  simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_comm

theorem tm_le (μ α α') : ‖tm μ α α'‖ ≤ 1 := by
  fin_cases μ <;> fin_cases α <;> fin_cases α' <;> simp [tm, pauli]

end WardProof.RadialRules

open WardProof.RadialRules WardProof.Radial Theory

/-- N5. `FieldTranslation` is a theorem of `got/`, not a hypothesis. -/
theorem WardProof.RadialRules (EC : Stmt.ExpansionCompatible) (VV : Stmt.VacuumValue) (SF : Stmt.StaticField)
    (RC : Stmt.RotationCovariance) : Ward.RadialRules := by
  intro T h n m N M S hn hm V hV W hW
  obtain ⟨vev, hv, vder, vδ, vr, -⟩ := VV T h
  have cj1 (g : SL2 × SL2) (α) (X : T.L) : T.δ α (T.rot g X) = T.rot g (∑ i, g.1.1 α i • T.δ i X) := by
    have k := (RC T h g.1⁻¹ g.2⁻¹ (T.rot g X)).2.1 α
    simp only [inv_inv_fst, inv_inv] at k
    rw [← k]; exact (rot_inv g _).symm
  have cj2 (g : SL2 × SL2) (α) (X : T.L) : T.δb α (T.rot g X) = T.rot g (∑ i, g.2.1 α i • T.δb i X) := by
    have k := (RC T h g.1⁻¹ g.2⁻¹ (T.rot g X)).2.2 α
    simp only [inv_inv_fst, inv_inv] at k
    rw [← k]; exact (rot_inv g _).symm
  have cj3 (g : SL2 × SL2) (α α') (X : T.L) : T.dd α α' (T.rot g X) =
      T.rot g (∑ β, ∑ β', (g.1.1 α β * g.2.1 α' β') • T.dd β β' X) := by
    have k := (RC T h g.1⁻¹ g.2⁻¹ (T.rot g X)).1 α α'
    simp only [inv_inv_fst, inv_inv] at k
    rw [← k]; exact (rot_inv g _).symm
  have n0 : n ≤ N := by omega
  have m0 : m ≤ M := by omega
  have n1 : n + 1 ≤ N := by omega
  have m1 : m + 1 ≤ M := by omega
  have pd (k) (V) (hV : V ∈ T.dim k) : T.par V ∈ T.dim k := h.rot_dim _ k V hV
  refine ⟨fun S' => compare EC SF RC h hv vr S n0 m0 hV hW S', fun α => ⟨?_, ?_⟩, fun μ => ?_⟩
  · refine product SF RC h hv vr S hn hm T.δ T.par (fun i V => (vδ i V).1) par_comm pd
      (fun i k V hV => h.dim_mono (by omega) (h.δ_dim i k V hV).1) 1
      (fun g h1 h2 α => ⟨_, fun i => entry_norm_bound_of_unitary h1 _ _, cj1 g α⟩) T.Q
      (fun i => (h.charge_vacuum i).1) (fun i v => ?_) (fun i V f => (h.variation i V f).1)
      (fun i V hV W hW => ((EC T h n m V hV W hW (res h S n0 m0)).2.1 (res h S n1 m0) (res h S n0 m1) i).1) hV hW α
    have k := h.charge_star i T.Ω v
    rw [(h.charge_vacuum i).2, Submodule.coe_zero, inner_zero_right, eq_comm, neg_eq_zero] at k
    rw [← inner_conj_symm, k, map_zero]
  · refine product SF RC h hv vr S hn hm T.δb T.par (fun i V => (vδ i V).2) par_comm pd
      (fun i k V hV => h.dim_mono (by omega) (h.δ_dim i k V hV).2) 1
      (fun g h1 h2 α => ⟨_, fun i => entry_norm_bound_of_unitary h2 _ _, cj2 g α⟩) T.Qb
      (fun i => (h.charge_vacuum i).2) (fun i v => ?_) (fun i V f => (h.variation i V f).2)
      (fun i V hV W hW => ((EC T h n m V hV W hW (res h S n0 m0)).2.1 (res h S n1 m0) (res h S n0 m1) i).2) hV hW α
    rw [h.charge_star, (h.charge_vacuum i).1, Submodule.coe_zero, inner_zero_left, neg_zero]
  · let u : Fin 4 → ℂ := fun μ => if μ = 0 then -1 else I
    have u0 (μ) : u μ ≠ 0 := by simp only [u]; split_ifs <;> simp
    have co (g : SL2 × SL2) (h1 : g.1.1 ∈ unitary M2) (h2 : g.2.1 ∈ unitary M2) (μ ν : Fin 4) :
        ‖∑ α, ∑ α', ∑ β, ∑ β', (1 / 2 : ℂ) * star (tm μ α α') * (g.1.1 α β * g.2.1 α' β') * tm ν β β'‖ ≤ 16 := by
      have b (α α' β β' : Fin 2) :
          ‖(1 / 2 : ℂ) * star (tm μ α α') * (g.1.1 α β * g.2.1 α' β') * tm ν β β'‖ ≤ 1 := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star]
        have a1 := tm_le μ α α'
        have a2 := tm_le ν β β'
        have a3 := entry_norm_bound_of_unitary h1 α β
        have a4 := entry_norm_bound_of_unitary h2 α' β'
        have a5 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
        exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ a5 (norm_nonneg _) a1) (by positivity)
          (mul_le_one₀ a3 (norm_nonneg _) a4)) (norm_nonneg _) a2
      refine (norm_sum_le_of_le _ fun α _ => norm_sum_le_of_le _ fun α' _ => norm_sum_le_of_le _ fun β _ =>
        norm_sum_le_of_le _ fun β' _ => b α α' β β').trans ?_
      norm_num
    refine product SF RC h hv vr S hn hm T.der 1 vder (fun _ _ => rfl) (fun _ _ h => h) h.der_dim 16
      (fun g h1 h2 μ => ⟨_, co g h1 h2 μ, fun X => ?_⟩) (fun μ => (u μ)⁻¹ • T.U.P μ)
      (fun i => ?_) (fun i v => ?_) (fun i V f => ?_)
      (fun i V hV W hW => (EC T h n m V hV W hW (res h S n0 m0)).2.2 (res h S hn m0) (res h S n0 hm) i) hV hW μ
    · have e : T.der μ (T.rot g X) = T.rot g (∑ α, ∑ α', ((1 / 2 : ℂ) * star (tm μ α α')) •
          ∑ β, ∑ β', (g.1.1 α β * g.2.1 α' β') • T.dd β β' X) := by
        rw [der_dd]
        simp only [cj3, map_smul, map_sum]
      rw [e]
      congr 1
      simp only [Theory.dd, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
      refine Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun α _ => Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun α' _ => Eq.trans ?_ Finset.sum_comm
      refine Finset.sum_congr rfl fun β _ => Eq.trans ?_ Finset.sum_comm
      simp only [mul_assoc]
    · rw [LinearMap.smul_apply, PoincareRep.P, LinearMap.smul_apply, (gen_vac h _).1, smul_zero, smul_zero]
    · rw [LinearMap.smul_apply, PoincareRep.P, LinearMap.smul_apply, Submodule.coe_smul, Submodule.coe_smul,
        inner_smul_right, inner_smul_right, (gen_vac h _).2, mul_zero, mul_zero]
    · rw [Module.End.one_apply, smul_mul_assoc, mul_smul_comm]
      refine (smul_sub (u i)⁻¹ _ _).symm.trans ?_
      rw [Proof.FieldTranslation T h i V f]
      exact inv_smul_smul₀ (u0 i) _

end GoT

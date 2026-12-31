import Recon.Proof.Sorted
import Recon.Proof.SortTools
import Recon.Proof.RotMul
import LatticeDag.XiTransfer

/-!
# Finite facts for the spin of the supercurrent

* `weights`: in the free multiplet up to dimension `7/2` the weights `(l, r)` satisfy `|l| + |r| ≤ 3`. So the two diagonal quarter turns determine the weight of a vector.
* `gen_top`: the diagonal matrices and one quarter turn in the plane `(0, 1)` of `E4` generate `SL2 × SL2`.
-/

noncomputable section

open Complex Matrix GoT GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Quarter

open Recon.Free

/-! ## Weights and the eighth roots of 1 -/

theorem inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

/-- `(1 + i)/√2`. -/
def ζ : ℂˣ := ⟨((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + I), ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - I),
  by linear_combination (1 - I ^ 2) * inv_sq - (1 / 2) * I_sq, by linear_combination (1 - I ^ 2) * inv_sq - (1 / 2) * I_sq⟩

theorem ζ_sq : (ζ : ℂ) ^ 2 = I := by
  change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + I)) ^ 2 = I
  linear_combination (1 + I) ^ 2 * inv_sq + (1 / 2) * I_sq

theorem ζ_order : orderOf ζ = 2 ^ (2 + 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4 : (ζ : ℂ) ^ 4 = -1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, ζ_sq, I_sq]
  refine orderOf_eq_prime_pow (fun h => ?_) ?_
  · have := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, show 2 ^ 2 = 4 from rfl, h4] at this
    norm_num at this
  · refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, show 2 ^ (2 + 1) = 4 * 2 from rfl, pow_mul, h4]; norm_num

theorem ζ_inj {a b : ℤ} (h : ζ ^ a = ζ ^ b) (hab : |a| ≤ 3) (hb : |b| ≤ 3) : a = b := by
  have d : (orderOf ζ : ℤ) ∣ a - b := orderOf_dvd_iff_zpow_eq_one.2 (by rw [_root_.zpow_sub, h, mul_inv_cancel])
  rw [ζ_order] at d
  rw [abs_le] at hab hb
  norm_num at d
  omega

/-! ## Selection for one operator -/

theorem select_one {V : Type*} [AddCommGroup V] [Module ℂ V] (R : Module.End ℂ V) {A : Set V} (hA : ∀ a ∈ A, ∃ ν : ℂ, R a = ν • a) {x : V} {m : ℂ}
    (hx : x ∈ Submodule.span ℂ A) (h : R x = m • x) : x ∈ Submodule.span ℂ {a ∈ A | R a = m • a} := by
  have hs : A ⊆ {a ∈ A | R a = m • a} ∪ {a ∈ A | R a ≠ m • a} := fun a ha => by
    by_cases e : R a = m • a
    exacts [.inl ⟨ha, e⟩, .inr ⟨ha, e⟩]
  have := Submodule.span_mono hs hx
  rw [Submodule.span_union, Submodule.mem_sup] at this
  obtain ⟨y, hy, z, hz, e⟩ := this
  have y1 : y ∈ R.eigenspace m := (Submodule.span_le.2 fun a ha => Module.End.mem_eigenspace_iff.2 ha.2) hy
  have z1 : z ∈ ⨆ ν, ⨆ (_ : ν ≠ m), R.eigenspace ν := by
    refine (Submodule.span_le.2 ?_) hz
    rintro a ⟨ha, n⟩
    obtain ⟨ν, hν⟩ := hA a ha
    exact Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem (fun e => n (e ▸ hν)) (Module.End.mem_eigenspace_iff.2 hν))
  have z2 : z ∈ R.eigenspace m := by
    rw [← eq_sub_iff_add_eq'] at e
    rw [e]; exact sub_mem (Module.End.mem_eigenspace_iff.2 h) y1
  have := (Module.End.eigenspaces_iSupIndep R m).le_bot ⟨z2, z1⟩
  rw [Submodule.mem_bot] at this
  rw [← e, this, add_zero]; exact hy

/-! ## The weights in dimension at most `7/2` -/

theorem ty_weight {t : Ty} : |t.lw| + |t.rw| + 2 ≤ (t.wt : ℤ) := by
  rw [Ty.wt_eq, Ty.lw, Ty.rw]
  push_cast
  have a : |((t.2.1 1 : ℕ) : ℤ) - t.2.1 0| ≤ t.2.1 0 + t.2.1 1 := abs_le.2 ⟨by omega, by omega⟩
  have b : |((t.2.2 1 : ℕ) : ℤ) - t.2.2 0| ≤ t.2.2 0 + t.2.2 1 := abs_le.2 ⟨by omega, by omega⟩
  linarith

theorem contr7 {y : Alg} (h : y ∈ Contr 7) : ∃ l r : ℤ, |l| + |r| ≤ 3 ∧ LW l y ∧ RW r y := by
  rcases h with ⟨s, t, -, -, w, rfl⟩ | ⟨s, t, u, hs, ht, hu, w, rfl⟩
  · refine ⟨_, _, ?_, lw_two s t, rw_two s t⟩
    have a := ty_weight (t := s); have b := ty_weight (t := t)
    have c : (s.wt : ℤ) + t.wt ≤ 7 := by exact_mod_cast w
    linarith [abs_add s.lw t.lw, abs_add s.rw t.rw]
  · have a := good_wt hs; have b := good_wt ht; have c := good_wt hu
    omega

/-- **The two diagonal quarter turns determine the weight.** -/
theorem weights {x : Alg} (hx : x ∈ Low 7) {l r : ℤ} (hl : |l| + |r| ≤ 3) (ha : rotA (Sl2.dg ζ⁻¹, Sl2.dg ζ⁻¹) x = (((ζ⁻¹ ^ (l + r) : ℂˣ)) : ℂ) • x)
    (hb : rotA (Sl2.dg ζ, Sl2.dg ζ⁻¹) x = (((ζ ^ (l - r) : ℂˣ)) : ℂ) • x) (z w : ℂˣ) : rotA (Sl2.dg z, Sl2.dg w) x = ((z ^ l * w ^ r : ℂˣ) : ℂ) • x := by
  have act {y : Alg} {a b : ℤ} (h : LW a y) (h' : RW b y) (z w : ℂˣ) : rotA (Sl2.dg z, Sl2.dg w) y = ((z ^ a * w ^ b : ℂˣ) : ℂ) • y := by
    rw [show (Sl2.dg z, Sl2.dg w) = (Sl2.dg z, 1) * (1, Sl2.dg w) by simp, rotMul, h' w, map_smul, h z, smul_smul, Units.val_mul, mul_comm]
  have x1 := select_one (rotA (Sl2.dg ζ⁻¹, Sl2.dg ζ⁻¹)).toLinearMap (fun y hy => by
    obtain ⟨a, b, -, h, h'⟩ := contr7 hy; exact ⟨_, act h h' _ _⟩) (low_contr (by norm_num) hx) ha
  have x2 := select_one (rotA (Sl2.dg ζ, Sl2.dg ζ⁻¹)).toLinearMap (fun y hy => by
    obtain ⟨a, b, -, h, h'⟩ := contr7 hy.1; exact ⟨_, act h h' _ _⟩) x1 hb
  have key : x ∈ LinearMap.ker ((rotA (Sl2.dg z, Sl2.dg w)).toLinearMap - ((z ^ l * w ^ r : ℂˣ) : ℂ) • LinearMap.id) := by
    refine (Submodule.span_le.2 ?_) x2
    rintro y ⟨⟨hy, e1⟩, e2⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change rotA (Sl2.dg z, Sl2.dg w) y - ((z ^ l * w ^ r : ℂˣ) : ℂ) • y = 0
    by_cases y0 : y = 0
    · rw [y0]; simp
    obtain ⟨a, b, hab, h, h'⟩ := contr7 hy
    have un {c d : ℂˣ} (e : (c : ℂ) • y = (d : ℂ) • y) : c = d := Units.ext (smul_left_injective ℂ y0 e)
    have p1 := un ((act h h' _ _).symm.trans e1)
    have p2 := un ((act h h' _ _).symm.trans e2)
    rw [← _root_.zpow_add, _root_.inv_zpow, _root_.inv_zpow, _root_.inv_inj] at p1
    rw [_root_.inv_zpow, ← _root_.zpow_sub] at p2
    have q1 := ζ_inj p1 ((abs_add _ _).trans hab) ((abs_add _ _).trans hl)
    have q2 := ζ_inj p2 ((abs_sub _ _).trans hab) ((abs_sub _ _).trans hl)
    obtain rfl : a = l := by omega
    obtain rfl : b = r := by omega
    rw [act h h', sub_self]
  exact sub_eq_zero.1 key

/-! ## Generation of the group -/

/-- `(1 - i σ₁)/√2`. -/
def turn1 : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • !![1, -I; -I, 1]

theorem gen_one {S : Subgroup SL2} {C : SL2} (hC : C.1 = turn1) (hd : ∀ z, Sl2.dg z ∈ S) (hc : ∀ z, C * Sl2.dg z * C⁻¹ ∈ S) (A : SL2) : A ∈ S := by
  refine LatticeDag.Xi.subgroup_top (fun z hz => ?_) (fun a b h => ?_) A
  · convert hd (Units.mk0 z hz) using 1
  · have u : (a - I * b) * (a + I * b) = 1 := by linear_combination h - b ^ 2 * I_sq
    convert hc ⟨a - I * b, a + I * b, u, by rw [mul_comm]; exact u⟩ using 1
    refine Subtype.ext ?_
    change !![a, b; -b, a] = C.1 * !![a - I * b, 0; 0, a + I * b] * (C⁻¹).1
    rw [SpecialLinearGroup.coe_inv, hC, turn1, adjugate_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (-(a - I * b) + I ^ 2 * (a + I * b)) * inv_sq + (1 / 2) * (a + I * b) * I_sq
    · linear_combination (-I * (a - I * b) + I * (a + I * b)) * inv_sq + b * I_sq
    · linear_combination (I * (a - I * b) - I * (a + I * b)) * inv_sq - b * I_sq
    · linear_combination (I ^ 2 * (a - I * b) - (a + I * b)) * inv_sq + (1 / 2) * (a - I * b) * I_sq

theorem gen_top {S : Subgroup (SL2 × SL2)} (hd : ∀ z w, (Sl2.dg z, Sl2.dg w) ∈ S) {κ : SL2 × SL2} (h1 : κ.1.1 = turn1) (h2 : κ.2.1 = turn1) (hκ : κ ∈ S)
    (g : SL2 × SL2) : g ∈ S := by
  have one : Sl2.dg 1 = 1 := Sl2.dg_one
  have a : (g.1, 1) ∈ S := gen_one (S := S.comap (MonoidHom.inl SL2 SL2)) h1 (fun z => by simpa [one] using hd z 1) (fun z => by
    have := S.mul_mem (S.mul_mem hκ (hd z 1)) (S.inv_mem hκ)
    simpa [one, Prod.mul_def] using this) g.1
  have b : (1, g.2) ∈ S := gen_one (S := S.comap (MonoidHom.inr SL2 SL2)) h2 (fun z => by simpa [one] using hd 1 z) (fun z => by
    have := S.mul_mem (S.mul_mem hκ (hd 1 z)) (S.inv_mem hκ)
    simpa [one, Prod.mul_def] using this) g.2
  simpa using S.mul_mem a b

end Recon.Quarter


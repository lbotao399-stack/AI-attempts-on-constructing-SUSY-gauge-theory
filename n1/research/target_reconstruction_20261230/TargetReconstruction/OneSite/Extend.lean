import TargetReconstruction.Statements.OneSite
import TargetReconstruction.OneSite.Steps

/-! # Extension of a local field from the origin -/

namespace TargetReconstruction
open Paper OneSite
noncomputable section

variable {N : ℕ+} {V : Type} [AddCommGroup V] [Module ℂ V]

private lemma oneSite_cycle (μ : Fin 4) (x : Lattice N) :
    ∏ i ∈ Finset.range N.val, sign μ (x + i • unitStep μ) = -1 := by
  classical
  let z : ZMod N.val := ↑(N.val / 2) - x μ
  have eq (i : ℕ) : AtSeam μ (x + i • unitStep μ) ↔ (i : ZMod N.val) = z := by
    simp only [AtSeam, unitStep, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, z, eq_sub_iff_add_eq]
    rw [nsmul_eq_mul, mul_one, add_comm]
  rw [Finset.prod_eq_single_of_mem z.val (Finset.mem_range.mpr z.val_lt)]
  · exact if_pos ((eq _).mpr (ZMod.natCast_zmod_val z))
  · intro i hi h
    apply if_neg
    intro hs
    exact h ((ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)).symm.trans (congrArg ZMod.val ((eq i).mp hs)))

private lemma oneSite_generator_pow (μ : Fin 4) (x : Lattice N) (a : Fin 4 × Fin 3) (k : ℕ) :
    (stepGluino μ ^ k) (gluino (x,a)) =
      (∏ i ∈ Finset.range k, sign μ (x + i • unitStep μ)) • gluino (x + k • unitStep μ, a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, map_smul, shift_generator, Finset.prod_range_succ, mul_smul, succ_nsmul, add_assoc]

private lemma oneSite_nsmul (x : Lattice N) : N.val • x = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma oneSite_gluino_pow (μ : Fin 4) : stepGluino (N := N) μ ^ N.val = gluinoParity := by
  apply ExteriorAlgebra.hom_ext
  apply (Pi.basisFun ℂ (Component N)).ext
  rintro ⟨x,a⟩
  rw [Pi.basisFun_apply]
  change (stepGluino μ ^ N.val) (gluino (x,a)) = gluinoParity (gluino (x,a))
  rw [oneSite_generator_pow, oneSite_cycle, oneSite_nsmul, add_zero]
  simp [gluinoParity, gluino]

private lemma oneSite_shift_pow (μ : Fin 4) (O : Obs N) (U : GaugeField (N*2)) (k : ℕ) :
    (shift N μ ^ k) O U =
      (stepGluino μ ^ k) (O fun e => U (e.1 + (k*2) • unitStep μ, e.2)) := by
  induction k generalizing U with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', AlgHom.mul_apply]
    change stepGluino μ ((shift N μ ^ k) O (stepLinks μ U)) = _
    rw [ih]
    simp only [stepLinks, Nat.succ_mul, add_smul, two_smul, add_assoc]

private lemma oneSite_period (μ : Fin 4) : shift N μ ^ N.val = parity N := by
  apply LinearMap.ext
  intro O
  funext U
  have e : (N.val * 2) • (unitStep μ : Paper.Lattice (N*2)) = 0 := oneSite_nsmul _
  rw [oneSite_shift_pow, oneSite_gluino_pow, e]
  simp only [add_zero]
  rfl

private def axis (μ : Fin 4) (z : ZMod N.val) : Module.End ℂ (Obs N) :=
  shift N μ ^ z.val * (if N.val / 2 < z.val then parity N else 1)

private lemma axis_comm (μ ν : Fin 4) (z : ZMod N.val) : Commute (shift N μ) (axis ν z) := by
  apply ((shift_comm μ ν).pow_right _).mul_right
  split
  · exact shift_parity μ
  · exact Commute.one_right _

private lemma axis_parity (μ : Fin 4) (z : ZMod N.val) : Commute (parity N) (axis μ z) := by
  apply ((shift_parity μ).symm.pow_right _).mul_right
  split
  · exact Commute.refl _
  · exact Commute.one_right _

private lemma axis_next (μ : Fin 4) (z : ZMod N.val) :
    shift N μ * axis μ z = axis μ (z + 1) * (if z = ↑(N.val / 2) then parity N else 1) := by
  have hv := z.val_lt
  have hz : z = ↑(N.val / 2) ↔ z.val = N.val / 2 := by
    rw [← (ZMod.val_injective N.val).eq_iff, ZMod.val_natCast_of_lt (by omega : N.val / 2 < N.val)]
  have hc : z + 1 = ↑(z.val + 1) := by simp
  unfold axis
  rw [← mul_assoc, ← pow_succ', hc, ZMod.val_natCast]
  simp only [hz]
  by_cases h : z.val + 1 = N.val
  · rw [h, Nat.mod_self, oneSite_period]
    split_ifs <;> first | omega | simp [parity_sq]
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> first | omega | simp [mul_assoc, parity_sq]

private def walk (l : List (Fin 4)) (x : Lattice N) : Module.End ℂ (Obs N) :=
  (l.map fun i => axis i (x i)).prod

private lemma walk_cons (i : Fin 4) (l : List (Fin 4)) (x : Lattice N) :
    walk (i :: l) x = axis i (x i) * walk l x := rfl

private lemma walk_parity (l : List (Fin 4)) (x : Lattice N) : Commute (parity N) (walk l x) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih => exact (axis_parity i (x i)).mul_right ih

private lemma walk_other (l : List (Fin 4)) (μ : Fin 4) (h : μ ∉ l) (x : Lattice N) :
    walk l (x + unitStep μ) = walk l x := by
  unfold walk
  congr 1
  apply List.map_congr_left
  intro i hi
  have hne : i ≠ μ := fun e => h (e ▸ hi)
  simp [unitStep, hne]

open Classical in
private lemma walk_next (l : List (Fin 4)) (hl : l.Nodup) (μ : Fin 4) (hm : μ ∈ l) (x : Lattice N) :
    shift N μ * walk l x = walk l (x + unitStep μ) * (if AtSeam μ x then parity N else 1) := by
  induction l with
  | nil => simp at hm
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    rw [walk_cons, walk_cons, ← mul_assoc]
    by_cases h : i = μ
    · subst i
      rw [axis_next, walk_other l μ hi, Pi.add_apply, unitStep, Pi.single_eq_same, mul_assoc, mul_assoc, AtSeam]
      split
      · rw [(walk_parity l x).eq]
      · simp
    · have he : (x + unitStep (N := N) μ) i = x i := by simp [unitStep, h]
      rw [he, (axis_comm μ i (x i)).eq, mul_assoc, ih ht ((List.mem_cons.mp hm).resolve_left (Ne.symm h)), mul_assoc]

private lemma walk_zero (l : List (Fin 4)) : walk l (0 : Paper.Lattice N) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [walk_cons, axis, ih]

private lemma walk_tame (l : List (Fin 4)) (x : Lattice N) (O : Obs N) (h : Tame O) :
    Tame (walk l x O) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    have ht (A : Obs N) (ha : Tame A) (k : ℕ) : Tame ((shift N i ^ k) A) := by
      induction k with
      | zero => simpa using ha
      | succ k hk =>
        rw [pow_succ', Module.End.mul_apply]
        exact stepTame N i _ hk
    rw [walk_cons, axis, Module.End.mul_apply, Module.End.mul_apply]
    apply ht
    split
    · exact ih.map gluinoParity.toLinearMap
    · exact ih

private lemma oneSite_unique {o : Ops V} (F G : SiteFields o N) (h : ∀ v, F.φ v 0 = G.φ v 0) : F = G := by
  have hx (x : Lattice N) : ∀ v, F.φ v x = G.φ v x := by
    refine siteInduction (fun y => ∀ v, F.φ v y = G.φ v y) h ?_ x
    intro y μ ih v
    rw [fieldNext F, fieldNext G, ih]
  have he : F.φ = G.φ := LinearMap.ext fun v => funext fun x => hx x v
  cases F
  cases G
  congr

/-- A tame parity-preserving field at the origin extends uniquely by signed lattice translations. -/
theorem fromOneSite : FromOneSite := by
  classical
  intro V _ _ o N φ ht hp
  let l := (Finset.univ : Finset (Fin 4)).toList
  let ψ : V →ₗ[ℂ] (Paper.Lattice N → Obs N) := LinearMap.pi fun x => (walk l x).comp φ
  have hpar (v : V) : φ (o.par v) = parity N (φ v) := funext (hp v)
  have hψ (v : V) (x : Lattice N) : ψ (o.par v) x = parity N (ψ v x) := by
    change walk l x (φ (o.par v)) = parity N (walk l x (φ v))
    rw [hpar, ← Module.End.mul_apply, (walk_parity l x).symm.eq, Module.End.mul_apply]
  have hs (μ : Fin 4) (v : V) (x : Lattice N) :
      shift N μ (ψ v x) = ψ (if AtSeam μ x then o.par v else v) (x + unitStep μ) := by
    change shift N μ (walk l x (φ v)) = walk l (x + unitStep μ) (φ _)
    rw [← Module.End.mul_apply, walk_next l Finset.univ.nodup_toList μ (by simp [l]), Module.End.mul_apply]
    split <;> simp [hpar]
  let F : SiteFields o N := {
    φ := ψ
    tame := fun v x => walk_tame l x (φ v) (ht v)
    parity := fun v x => congrFun (hψ v x)
    step := fun μ v x => congrFun (hs μ v x) }
  have h0 (v : V) : F.φ v 0 = φ v := by
    change walk l 0 (φ v) = φ v
    rw [walk_zero, Module.End.one_apply]
  exact ⟨F, h0, fun G hG => oneSite_unique G F fun v => (hG v).trans (h0 v).symm⟩

end
end TargetReconstruction

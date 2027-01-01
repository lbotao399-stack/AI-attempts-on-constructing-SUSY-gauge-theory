import TargetReconstruction.Statements.AuxiliarySplit
import TargetAuxiliaryPositive.GrassmannDeriv
import TargetAuxiliaryPositive.SymmetriesSeam

/-!
# Clauses `(L4) MassGram` and `(L5) BerezinGram` of `Statements/AuxiliarySplit.lean`

Proves:
- Graded commutativity, parity decomposition, and `berezinOn (grassDeriv p x) = 0`.
- `massGram_proved : TargetReconstruction.Step05.MassGram` (L4).
- `berezinGram_proved : TargetReconstruction.Step05.BerezinGram` (L5).
-/

namespace TargetAuxiliaryPositive
open Matrix Complex Paper TargetReconstruction TargetReconstruction.Step05
open scoped BigOperators ComplexConjugate

noncomputable section

/-! ## 1. Parity, graded commutativity, and `berezinOn (grassDeriv p x) = 0` -/

section GrassmannParity

variable {n : Type}

theorem involute_eq_grassParity (x : Grass n) :
    CliffordAlgebra.involute x = grassParity x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [AlgHom.commutes]
  | ι v =>
    rw [grassParity_ι]
    exact CliffordAlgebra.involute_ι v
  | mul a b ha hb =>
    rw [map_mul, map_mul, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb]

theorem involute_gen [DecidableEq n] (p : n) :
    CliffordAlgebra.involute (gen p) = -gen p := by
  rw [involute_eq_grassParity, grassParity_gen]

theorem grassParity_involutive (x : Grass n) :
    grassParity (grassParity x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes]
  | ι v => simp [grassParity_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

def evenPart (x : Grass n) : Grass n := (1 / 2 : ℂ) • (x + grassParity x)
def oddPart (x : Grass n) : Grass n := (1 / 2 : ℂ) • (x - grassParity x)

theorem evenPart_add_oddPart (x : Grass n) : evenPart x + oddPart x = x := by
  unfold evenPart oddPart
  rw [← smul_add]
  have h : (x + grassParity x) + (x - grassParity x) = (2 : ℂ) • x := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

theorem ofParity_evenPart (x : Grass n) : OfParity 1 (evenPart x) := by
  unfold OfParity evenPart
  rw [involute_eq_grassParity, map_smul, map_add, grassParity_involutive, add_comm]
  simp

theorem ofParity_oddPart (x : Grass n) : OfParity (-1) (oddPart x) := by
  unfold OfParity oddPart
  rw [involute_eq_grassParity, map_smul, map_sub, grassParity_involutive]
  have h : grassParity x - x = -(x - grassParity x) := by abel
  rw [h, smul_neg]
  simp

private lemma ι_mul_comm_parity (v : n → ℂ) (y : Grass n) :
    ExteriorAlgebra.ι ℂ v * y = grassParity y * ExteriorAlgebra.ι ℂ v := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r =>
    simp [AlgHom.commutes, Algebra.commutes]
  | ι w =>
    rw [grassParity_ι, neg_mul]
    have h1 : (ExteriorAlgebra.ι ℂ v + ExteriorAlgebra.ι ℂ w) *
        (ExteriorAlgebra.ι ℂ v + ExteriorAlgebra.ι ℂ w) = 0 := by
      rw [← map_add]; exact ExteriorAlgebra.ι_sq_zero _
    have h2 : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v = 0 := ExteriorAlgebra.ι_sq_zero _
    have h3 : ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ w = 0 := ExteriorAlgebra.ι_sq_zero _
    have hsum : ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w +
        ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v = 0 := by
      calc
        _ = (ExteriorAlgebra.ι ℂ v + ExteriorAlgebra.ι ℂ w) *
              (ExteriorAlgebra.ι ℂ v + ExteriorAlgebra.ι ℂ w) -
            ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ v -
            ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ w := by noncomm_ring
        _ = 0 := by rw [h1, h2, h3]; simp
    exact eq_neg_of_add_eq_zero_left hsum
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb =>
    rw [mul_add, map_add, add_mul, ha, hb]

private lemma even_odd_comm_aux (x : Grass n) :
    (∀ y : Grass n, evenPart x * y = y * evenPart x) ∧
    (∀ y : Grass n, oddPart x * y = grassParity y * oddPart x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    have he : evenPart (algebraMap ℂ (Grass n) r) = algebraMap ℂ (Grass n) r := by
      unfold evenPart; rw [AlgHom.commutes, ← two_smul ℂ, smul_smul]; norm_num
    have ho : oddPart (algebraMap ℂ (Grass n) r) = 0 := by
      unfold oddPart; rw [AlgHom.commutes, sub_self, smul_zero]
    rw [he, ho]
    exact ⟨fun y => Algebra.commutes r y, fun y => by simp⟩
  | ι v =>
    have he : evenPart (ExteriorAlgebra.ι ℂ v) = 0 := by
      unfold evenPart; rw [grassParity_ι, add_neg_cancel, smul_zero]
    have ho : oddPart (ExteriorAlgebra.ι ℂ v) = ExteriorAlgebra.ι ℂ v := by
      unfold oddPart; rw [grassParity_ι, sub_neg_eq_add, ← two_smul ℂ, smul_smul]; norm_num
    rw [he, ho]
    exact ⟨fun y => by simp, fun y => ι_mul_comm_parity v y⟩
  | add a b ha hb =>
    have he : evenPart (a + b) = evenPart a + evenPart b := by
      unfold evenPart; rw [map_add, ← smul_add]; congr 1; abel
    have ho : oddPart (a + b) = oddPart a + oddPart b := by
      unfold oddPart; rw [map_add, ← smul_add]; congr 1; abel
    rw [he, ho]
    exact ⟨fun y => by rw [add_mul, mul_add, ha.1 y, hb.1 y],
           fun y => by rw [add_mul, mul_add, ha.2 y, hb.2 y]⟩
  | mul a b ha hb =>
    have he : evenPart (a * b) = evenPart a * evenPart b + oddPart a * oddPart b := by
      unfold evenPart oddPart
      rw [map_mul]
      simp only [smul_mul_smul_comm, ← smul_add]
      have h1 : (a + grassParity a) * (b + grassParity b) +
          (a - grassParity a) * (b - grassParity b) =
          (2 : ℂ) • (a * b + grassParity a * grassParity b) := by
        rw [two_smul]; noncomm_ring
      rw [h1, smul_smul]
      congr 1; norm_num
    have ho : oddPart (a * b) = evenPart a * oddPart b + oddPart a * evenPart b := by
      unfold evenPart oddPart
      rw [map_mul]
      simp only [smul_mul_smul_comm, ← smul_add]
      have h1 : (a + grassParity a) * (b - grassParity b) +
          (a - grassParity a) * (b + grassParity b) =
          (2 : ℂ) • (a * b - grassParity a * grassParity b) := by
        rw [two_smul]; noncomm_ring
      rw [h1, smul_smul]
      congr 1; norm_num
    rw [he, ho]
    refine ⟨fun y => ?_, fun y => ?_⟩
    · rw [add_mul, mul_add, mul_assoc, hb.1 y, ← mul_assoc, ha.1 y, mul_assoc]
      congr 1
      rw [mul_assoc, hb.2 y, ← mul_assoc, ha.2 (grassParity y), grassParity_involutive, mul_assoc]
    · rw [add_mul, mul_add, mul_assoc, hb.2 y, ← mul_assoc, ha.1 (grassParity y), mul_assoc]
      congr 1
      rw [mul_assoc, hb.1 y, ← mul_assoc, ha.2 y, mul_assoc]

theorem ofParity_one_comm {x : Grass n} (hx : OfParity 1 x) (y : Grass n) :
    x * y = y * x := by
  have he : evenPart x = x := by
    unfold evenPart
    rw [← involute_eq_grassParity, hx]
    simp [← two_smul ℂ, smul_smul]
  rw [← he]
  exact (even_odd_comm_aux x).1 y

theorem ofParity_neg_one_comm {x : Grass n} (hx : OfParity (-1) x) (y : Grass n) :
    x * y = grassParity y * x := by
  have ho : oddPart x = x := by
    unfold oddPart
    rw [← involute_eq_grassParity, hx]
    simp [sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  rw [← ho]
  exact (even_odd_comm_aux x).2 y

theorem ofParity_mul_comm {s t : ℤˣ} {x y : Grass n} (hx : OfParity s x) (hy : OfParity t y) :
    x * y = (if s = -1 ∧ t = -1 then (-1 : ℂ) else 1) • (y * x) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp [ofParity_one_comm hx y]
  · rw [ofParity_neg_one_comm hx y, ← involute_eq_grassParity, hy, smul_mul_assoc]
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp

theorem ofParity_mul {s t : ℤˣ} {x y : Grass n} (hx : OfParity s x) (hy : OfParity t y) :
    OfParity (s * t) (x * y) := by
  unfold OfParity at hx hy ⊢
  rw [map_mul, hx, hy, smul_mul_smul_comm]
  simp

theorem gaussianOn_comm [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (y : Grass n) :
    gaussianOn M * y = y * gaussianOn M := by
  apply ofParity_one_comm _ y
  unfold OfParity
  rw [involute_eq_grassParity, grassParity_gaussianOn]
  simp

private lemma grassDeriv_list_lower [DecidableEq n] (p : n) (l : List n) :
    ∃ (L : List (ℂ × List n)),
      (∀ t ∈ L, t.2.length + 1 = l.length) ∧
      grassDeriv p (l.map gen).prod = (L.map fun t => t.1 • (t.2.map gen).prod).sum := by
  induction l with
  | nil =>
    exact ⟨[], by simp, by simp [grassDeriv_one]⟩
  | cons q l ih =>
    obtain ⟨L, hlen, heq⟩ := ih
    refine ⟨((if q = p then (1 : ℂ) else 0), l) :: L.map (fun t => (-t.1, q :: t.2)), ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.mem_map] at ht
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · simp
      · simp [hlen u hu]
    · simp only [List.map_cons, List.prod_cons, grassDeriv_mul, grassParity_gen, grassDeriv_gen,
        heq, List.sum_cons, List.map_map]
      rw [add_comm]
      congr 1
      · split_ifs <;> simp
      · rw [neg_mul]
        clear hlen heq
        induction L with
        | nil => simp
        | cons u L' ihL =>
          simp only [List.map_cons, List.sum_cons, mul_add, neg_add, ihL, Function.comp_apply,
            List.prod_cons, mul_smul_comm, neg_smul]

private lemma berezinOn_list_lt [Fintype n] [DecidableEq n] (l : List n)
    (hl : l.length < Fintype.card n) :
    berezinOn (l.map gen).prod = 0 := by
  have hι : (l.map gen).prod = ExteriorAlgebra.ιMulti ℂ l.length (fun j : Fin l.length => Pi.single l[j] 1) := by
    rw [ExteriorAlgebra.ιMulti_apply]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [gen]
  rw [hι]
  unfold berezinOn
  rw [ExteriorAlgebra.liftAlternating_apply_ιMulti, dif_neg (by omega)]
  rfl

theorem berezinOn_grassDeriv_eq_zero [Fintype n] [DecidableEq n] (p : n) (x : Grass n) :
    berezinOn (grassDeriv p x) = 0 := by
  have hlin : (berezinOn : Grass n →ₗ[ℂ] ℂ).comp (grassDeriv p) = 0 := by
    refine ExteriorAlgebra.lhom_ext fun k => ?_
    ext v
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    by_cases hgt : Fintype.card n < k
    · rw [ιMulti_eq_zero_of_gt hgt v, map_zero, map_zero]
    · have hle : k ≤ Fintype.card n := by omega
      have expand : ∀ j, v j = ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) := by
        intro j; ext q; simp [Finset.sum_apply, Pi.single_apply]
      have hι : ExteriorAlgebra.ιMulti ℂ k v =
          ∑ f : Fin k → n, (∏ j, v j (f j)) •
            ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1) := by
        conv_lhs => rw [show v = fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ) from funext expand]
        rw [show (ExteriorAlgebra.ιMulti ℂ k) (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) =
          (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap (fun j => ∑ q : n, v j q • (Pi.single q 1 : n → ℂ)) from rfl]
        rw [MultilinearMap.map_sum_finset]
        apply Finset.sum_congr rfl; intro f _
        exact (ExteriorAlgebra.ιMulti ℂ k).map_smul_univ _ _
      rw [hι, map_sum, map_sum]
      apply Finset.sum_eq_zero; intro f _
      rw [map_smul, map_smul, smul_eq_mul]
      suffices h0 : berezinOn (grassDeriv p ((List.ofFn f).map gen).prod) = 0 by
        have hlist : ExteriorAlgebra.ιMulti ℂ k (fun j => Pi.single (f j) 1) =
            ((List.ofFn f).map gen).prod := by
          rw [ExteriorAlgebra.ιMulti_apply, List.map_ofFn]; rfl
        rw [hlist, h0, mul_zero]
      obtain ⟨L, hlen, heq⟩ := grassDeriv_list_lower p (List.ofFn f)
      rw [heq, map_list_sum, List.map_map]
      apply List.sum_eq_zero
      intro z hz
      simp only [List.mem_map, Function.comp_apply] at hz
      obtain ⟨t, ht, rfl⟩ := hz
      have hlt : t.2.length < Fintype.card n := by
        have := hlen t ht
        simp only [List.length_ofFn] at this
        omega
      rw [map_smul, berezinOn_list_lt t.2 hlt, smul_zero]
  exact congrArg (fun f => f x) hlin

theorem berezinOn_ofParity_neg_one [Fintype n] [DecidableEq n]
    (hcard : Even (Fintype.card n)) {x : Grass n} (hx : OfParity (-1) x) :
    berezinOn x = 0 := by
  have hsub : ∀ y : Grass n, subst (-1 : Matrix n n ℂ) y = CliffordAlgebra.involute y := by
    intro y
    rw [involute_eq_grassParity]
    induction y using ExteriorAlgebra.induction with
    | algebraMap r => simp [AlgHom.commutes]
    | ι v =>
      unfold subst grassParity
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      congr 1; ext p; simp
    | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  have hb := berezin_subst (-1 : Matrix n n ℂ) x
  rw [hsub x, hx, map_smul, Matrix.det_neg, Matrix.det_one, mul_one] at hb
  have hpow : (-1 : ℂ) ^ Fintype.card n = 1 := hcard.neg_one_pow
  rw [hpow, one_mul] at hb
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hb
  have h2 : (2 : ℂ) * berezinOn x = 0 := by linear_combination -hb
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end GrassmannParity

/-! ## 2. Mirror spin matrix & half-lattice geometry -/

section HalfGeometry

def mirrorSpin : Matrix (Fin 4) (Fin 4) ℂ := -(chargeConj * gamma 3)

lemma mirrorSpin_transpose : mirrorSpinᵀ = mirrorSpin := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [mirrorSpin, chargeConj, gamma]

lemma mirrorSpin_conj : mirrorSpin.map star = mirrorSpin := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [mirrorSpin, chargeConj, gamma]

lemma mirrorSpin_sq : mirrorSpin * mirrorSpin = 1 := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [mirrorSpin, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma mirrorSpin_charge : mirrorSpin * chargeConj * mirrorSpin = -chargeConj := by
  ext s t; fin_cases s <;> fin_cases t <;>
    simp [mirrorSpin, chargeConj, gamma, Matrix.mul_apply, Fin.sum_univ_four]

lemma mirrorSpin_real_entries (α β : Fin 4) : star (mirrorSpin α β) = mirrorSpin α β := by
  have := congrFun (congrFun mirrorSpin_conj α) β
  simpa using this

variable {N : ℕ+}

def isHalfSite (x : Lattice N) : Prop :=
  (x 3).valMinAbs < 0 ∨ x 3 = ((N.val / 2 : ℕ) : ZMod N.val)

instance (x : Lattice N) : Decidable (isHalfSite x) := by
  unfold isHalfSite; infer_instance

lemma mirrorGluinoSite_involutive (x : Lattice N) :
    mirrorGluinoSite (mirrorGluinoSite x) = x := by
  funext i
  by_cases h : i = 3
  · subst h; simp [mirrorGluinoSite]
  · simp [mirrorGluinoSite, h]

lemma isHalfSite_iff_ge (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P) (x : Lattice N) :
    isHalfSite x ↔ P ≤ (x 3).val := by
  have hPdiv : N.val / 2 = P := by omega
  have hvalP : ((P : ZMod N.val)).val = P := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hlt : (x 3).val < N.val := ZMod.val_lt (x 3)
  have hmin : (x 3).valMinAbs < 0 ↔ P < (x 3).val := by
    have haux : ∀ {n : ℕ} (hn : 0 < n) (z : ZMod n), z.valMinAbs < 0 ↔ n / 2 < z.val := by
      intro n hn z
      cases n with
      | zero => omega
      | succ m =>
        have hz : z.val < m + 1 := ZMod.val_lt z
        simp only [ZMod.valMinAbs]
        split_ifs with h <;> constructor <;> intro hk <;> omega
    simpa only [hPdiv] using haux N.pos (x 3)
  have heq : x 3 = ((N.val / 2 : ℕ) : ZMod N.val) ↔ (x 3).val = P := by
    rw [hPdiv]
    constructor
    · intro h; rw [h, hvalP]
    · intro h; apply ZMod.val_injective N.val; rw [h, hvalP]
  unfold isHalfSite
  rw [hmin, heq]
  omega

lemma isHalfSite_mirror_iff (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P) (x : Lattice N) :
    isHalfSite (mirrorGluinoSite x) ↔ ¬ isHalfSite x := by
  rw [isHalfSite_iff_ge P hP hN, isHalfSite_iff_ge P hP hN]
  have hlt : (x 3).val < N.val := ZMod.val_lt (x 3)
  have hval : (mirrorGluinoSite x 3).val = N.val - 1 - (x 3).val := by
    have h1 : mirrorGluinoSite x 3 = -(x 3) - 1 := by simp [mirrorGluinoSite]; abel
    rw [h1]
    have hsum : (-(x 3) - 1 : ZMod N.val) = ((N.val - 1 - (x 3).val : ℕ) : ZMod N.val) := by
      have hcast : ((N.val - 1 - (x 3).val : ℕ) : ZMod N.val) + ((x 3).val : ZMod N.val) + 1 = 0 := by
        have hnat : N.val - 1 - (x 3).val + (x 3).val + 1 = N.val := by omega
        have : (((N.val - 1 - (x 3).val + (x 3).val + 1 : ℕ) : ZMod N.val)) = 0 := by
          rw [hnat, ZMod.natCast_self]
        push_cast at this
        exact this
      rw [ZMod.natCast_zmod_val] at hcast
      linear_combination -hcast
    rw [hsum, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hval]
  omega

lemma mirror_sum_finset {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {ι : Type*} (s : Finset ι) (f : ι → Grassmann N) :
    θ (∑ i ∈ s, f i) = ∑ i ∈ s, θ (f i) := by
  classical
  have h0 : θ 0 = 0 := by simpa using hθ.smul 0 0
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hθ.add, ih]

lemma mirror_grassParity {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (x : Grassmann N) :
    grassParity (θ x) = θ (grassParity x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one, map_smul, map_one]
    simp [hθ.smul, hθ.one]
  | ι v =>
    have hv : v = ∑ p : Component N, v p • (Pi.single p 1 : Component N → ℂ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum]
    simp only [map_smul, grassParity_ι]
    rw [mirror_sum_finset hθ, mirror_sum_finset hθ, map_sum]
    apply Finset.sum_congr rfl; intro ⟨x, α, a⟩ _
    have hneg : v (x, α, a) • -(ExteriorAlgebra.ι ℂ (Pi.single (x, α, a) (1 : ℂ))) =
        (-v (x, α, a)) • gluino (x, α, a) := by
      rw [smul_neg, ← neg_smul]; rfl
    rw [hneg, hθ.smul, hθ.smul, map_smul, map_neg]
    change conj (v (x, α, a)) • grassParity (θ (gluino (x, α, a))) =
      (-conj (v (x, α, a))) • θ (gluino (x, α, a))
    rw [hθ.gluino, map_sum, neg_smul]
    rw [← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro β _
    rw [map_smul, ← smul_neg]
    congr 1
    exact grassParity_gen (mirrorGluinoSite x, β, a)
  | mul a b ha hb =>
    rw [hθ.mul, map_mul, map_mul, hθ.mul, ha, hb]
  | add a b ha hb =>
    rw [hθ.add, map_add, map_add, hθ.add, ha, hb]

lemma mirror_ofParity {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {s : ℤˣ} {x : Grassmann N} (hx : OfParity s x) : OfParity s (θ x) := by
  unfold OfParity at hx ⊢
  rw [involute_eq_grassParity, mirror_grassParity hθ, ← involute_eq_grassParity, hx, hθ.smul]
  simp

lemma grassParity_mem_halfSites {x : Grassmann N} (hx : x ∈ halfSites N) :
    grassParity x ∈ halfSites N := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro g ⟨z, α, a, hz, rfl⟩
    change grassParity (gen (z, α, a)) ∈ halfSites N
    rw [grassParity_gen]
    exact neg_mem (Algebra.subset_adjoin ⟨z, α, a, hz, rfl⟩)
  · intro r
    rw [AlgHom.commutes]
    exact algebraMap_mem _ r
  · intro a b _ _ ha hb
    rw [map_add]; exact add_mem ha hb
  · intro a b _ _ ha hb
    rw [map_mul]; exact mul_mem ha hb

end HalfGeometry

/-! ## 3. Clause `(L4) MassGram` -/

section MassGramProof

variable {N : ℕ+}

def massHalf (m : ℝ) : FieldOp N :=
  Matrix.of fun p q => if isHalfSite p.1 ∧ isHalfSite q.1 then (m • onSpin chargeConj) p q else 0

def massOther (m : ℝ) : FieldOp N :=
  Matrix.of fun p q => if ¬ isHalfSite p.1 ∧ ¬ isHalfSite q.1 then (m • onSpin chargeConj) p q else 0

private lemma massHalf_add_massOther (m : ℝ) :
    massHalf (N := N) m + massOther m = m • onSpin chargeConj := by
  ext p q
  simp only [Matrix.add_apply, massHalf, massOther, Matrix.of_apply]
  by_cases hpq : p.1 = q.1
  · by_cases hp : isHalfSite p.1
    · have hq : isHalfSite q.1 := hpq ▸ hp
      simp [hp, hq]
    · have hq : ¬ isHalfSite q.1 := hpq ▸ hp
      simp [hp, hq]
  · simp [onSpin, hpq]

private lemma form_massHalf_mem (m : ℝ) :
    Paper.form (massHalf (N := N) m) ∈ halfSites N := by
  unfold Paper.form
  refine Subalgebra.smul_mem _ (Subalgebra.sum_mem _ fun p _ =>
    Subalgebra.sum_mem _ fun q _ => ?_) _
  by_cases h : isHalfSite p.1 ∧ isHalfSite q.1
  · refine Subalgebra.smul_mem _ (mul_mem ?_ ?_) _
    · exact Algebra.subset_adjoin ⟨p.1, p.2.1, p.2.2, h.1, rfl⟩
    · exact Algebra.subset_adjoin ⟨q.1, q.2.1, q.2.2, h.2, rfl⟩
  · simp [massHalf, h]

private lemma gaussian_massHalf_mem (m : ℝ) :
    gaussianOn (massHalf (N := N) m) ∈ halfSites N := by
  unfold gaussianOn
  refine Subalgebra.sum_mem _ fun k _ =>
    Subalgebra.smul_mem _ (pow_mem (form_massHalf_mem m) k) _

private lemma mirror_form_massHalf (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) (m : ℝ) :
    θ (Paper.form (massHalf (N := N) m)) = Paper.form (massOther (N := N) m) := by
  have hform_site : ∀ (M : FieldOp N) (Psite : Lattice N → Prop) [DecidablePred Psite],
      (∀ p q, M p q = if Psite p.1 ∧ Psite q.1 then (m • onSpin chargeConj) p q else 0) →
      Paper.form M = (1 / 2 : ℂ) • ∑ x : Lattice N, if Psite x then
        ∑ a : Fin 3, ∑ α : Fin 4, ∑ β : Fin 4,
          ((m : ℂ) * chargeConj α β) • (gluino (x, α, a) * gluino (x, β, a)) else 0 := by
    intro M Psite _ hM
    unfold Paper.form
    congr 1
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : Psite x
    · rw [if_pos hx]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hcoll : ∀ α : Fin 4, ∀ a : Fin 3,
          (∑ y : Lattice N, ∑ β : Fin 4, ∑ b : Fin 3,
            M (x, α, a) (y, β, b) • (gen (x, α, a) * gen (y, β, b))) =
          ∑ β : Fin 4, ((m : ℂ) * chargeConj α β) • (gluino (x, α, a) * gluino (x, β, a)) := by
        intro α a
        rw [Finset.sum_eq_single x]
        · apply Finset.sum_congr rfl; intro β _
          rw [Finset.sum_eq_single a]
          · rw [hM]; simp [hx, onSpin, Complex.real_smul]; rfl
          · intro b _ hb; rw [hM]; simp [hx, onSpin, Matrix.one_apply, Ne.symm hb]
          · simp
        · intro y _ hy
          apply Finset.sum_eq_zero; intro β _
          apply Finset.sum_eq_zero; intro b _
          rw [hM]; simp [onSpin, Ne.symm hy]
        · simp
      simp_rw [hcoll]
      rw [Finset.sum_comm]
    · rw [if_neg hx]
      apply Finset.sum_eq_zero; intro ⟨α, a⟩ _
      apply Finset.sum_eq_zero; intro q _
      rw [hM]; simp [hx]
  rw [hform_site (massHalf m) isHalfSite (fun _ _ => rfl),
      hform_site (massOther m) (fun x => ¬ isHalfSite x) (fun _ _ => rfl)]
  rw [hθ.smul, show conj (1 / 2 : ℂ) = (1 / 2 : ℂ) by
    have h := Complex.conj_ofReal (1 / 2 : ℝ); simpa using h]
  congr 1
  rw [mirror_sum_finset hθ]
  let eSite : Lattice N ≃ Lattice N :=
    ⟨mirrorGluinoSite, mirrorGluinoSite, mirrorGluinoSite_involutive, mirrorGluinoSite_involutive⟩
  rw [← eSite.sum_comp]
  apply Finset.sum_congr rfl; intro x _
  dsimp only [eSite, Equiv.coe_fn_mk]
  by_cases hx : isHalfSite x
  · have hmx : ¬ isHalfSite (mirrorGluinoSite x) := by
      rw [isHalfSite_mirror_iff P hP hN x]; exact not_not.mpr hx
    rw [if_neg hmx, if_neg (not_not.mpr hx)]
    simpa using hθ.smul 0 0
  · have hmx : isHalfSite (mirrorGluinoSite x) := (isHalfSite_mirror_iff P hP hN x).mpr hx
    rw [if_pos hmx, if_pos hx]
    rw [mirror_sum_finset hθ]
    apply Finset.sum_congr rfl; intro a _
    rw [mirror_sum_finset hθ]
    have hinner :
        (∑ α : Fin 4, θ (∑ β : Fin 4,
          ((m : ℂ) * chargeConj α β) • (gluino (mirrorGluinoSite x, α, a) *
            gluino (mirrorGluinoSite x, β, a)))) =
        ∑ δ : Fin 4, ∑ γ : Fin 4,
          ((m : ℂ) * chargeConj δ γ) • (gluino (x, δ, a) * gluino (x, γ, a)) := by
      have hexp : ∀ α : Fin 4,
          θ (∑ β : Fin 4, ((m : ℂ) * chargeConj α β) •
            (gluino (mirrorGluinoSite x, α, a) * gluino (mirrorGluinoSite x, β, a))) =
          ∑ β : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4,
            ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
              (gluino (x, δ, a) * gluino (x, γ, a)) := by
        intro α
        rw [mirror_sum_finset hθ]
        apply Finset.sum_congr rfl; intro β _
        rw [hθ.smul, hθ.mul, hθ.gluino, hθ.gluino, mirrorGluinoSite_involutive]
        have hconj_c : conj ((m : ℂ) * chargeConj α β) = (m : ℂ) * chargeConj α β := by
          rw [map_mul, Complex.conj_ofReal]
          congr 1
          have := congrFun (congrFun charge_conj α) β
          simpa using this
        rw [hconj_c, Finset.sum_mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl; intro δ _
        rw [Finset.smul_sum]
        apply Finset.sum_congr rfl; intro γ _
        rw [smul_mul_smul_comm, smul_smul]
        congr 1
        change (m : ℂ) * chargeConj α β * (mirrorSpin δ β * mirrorSpin γ α) = _
        ring
      simp_rw [hexp]
      calc
        ∑ α : Fin 4, ∑ β : Fin 4, ∑ δ : Fin 4, ∑ γ : Fin 4,
            ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
              (gluino (x, δ, a) * gluino (x, γ, a))
            = ∑ α : Fin 4, ∑ δ : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
                ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                  (gluino (x, δ, a) * gluino (x, γ, a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ δ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4,
              ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                (gluino (x, δ, a) * gluino (x, γ, a)) := Finset.sum_comm
        _ = ∑ δ : Fin 4, ∑ α : Fin 4, ∑ γ : Fin 4, ∑ β : Fin 4,
              ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                (gluino (x, δ, a) * gluino (x, γ, a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ δ : Fin 4, ∑ γ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
              ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                (gluino (x, δ, a) * gluino (x, γ, a)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ δ : Fin 4, ∑ γ : Fin 4,
              ((m : ℂ) * chargeConj δ γ) • (gluino (x, δ, a) * gluino (x, γ, a)) := by
              apply Finset.sum_congr rfl; intro δ _
              apply Finset.sum_congr rfl; intro γ _
              have hsum2 : (∑ α : Fin 4, ∑ β : Fin 4,
                  ((m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                    (gluino (x, δ, a) * gluino (x, γ, a))) =
                  (∑ α : Fin 4, ∑ β : Fin 4,
                    (m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) •
                    (gluino (x, δ, a) * gluino (x, γ, a)) := by
                simp_rw [← Finset.sum_smul]
              rw [hsum2]
              congr 1
              have hmat : (∑ α : Fin 4, ∑ β : Fin 4,
                  chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) = chargeConj δ γ := by
                have h1 := congrFun (congrFun mirrorSpin_charge γ) δ
                have h2 := congrFun (congrFun charge_skew δ) γ
                have h3 : (mirrorSpin * chargeConj * mirrorSpin) γ δ =
                    ∑ α : Fin 4, ∑ β : Fin 4, mirrorSpin γ α * chargeConj α β * mirrorSpin β δ := by
                  simp only [Matrix.mul_apply, Finset.sum_mul]
                  exact Finset.sum_comm
                have htr : ∀ β : Fin 4, mirrorSpin β δ = mirrorSpin δ β := fun β => by
                  have := congrFun (congrFun mirrorSpin_transpose δ) β
                  simpa using this
                have hsum_eq : (∑ α : Fin 4, ∑ β : Fin 4,
                    chargeConj α β * mirrorSpin δ β * mirrorSpin γ α) =
                    (mirrorSpin * chargeConj * mirrorSpin) γ δ := by
                  rw [h3]
                  apply Finset.sum_congr rfl; intro α _
                  apply Finset.sum_congr rfl; intro β _
                  rw [htr β]; ring
                rw [hsum_eq, h1]
                simp only [Matrix.neg_apply]
                simp only [Matrix.transpose_apply, Matrix.neg_apply] at h2
                linear_combination -h2
              calc
                ∑ α : Fin 4, ∑ β : Fin 4, (m : ℂ) * chargeConj α β * mirrorSpin δ β * mirrorSpin γ α
                    = (m : ℂ) * ∑ α : Fin 4, ∑ β : Fin 4,
                        chargeConj α β * mirrorSpin δ β * mirrorSpin γ α := by
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro α _
                      rw [Finset.mul_sum]
                      apply Finset.sum_congr rfl; intro β _
                      ring
                _ = (m : ℂ) * chargeConj δ γ := by rw [hmat]
    exact hinner

/-- **(L4) `MassGram`**: multiplying a Gram family by `gaussian (m • onSpin chargeConj)`
preserves `Gram θ (halfSites N)`. -/
theorem massGram_proved : MassGram := by
  intro N θ m ι _ Φ hN hθ hΦ
  obtain ⟨P, hP2⟩ := hN
  have hN2P : N.val = 2 * P := by omega
  have hPpos : 0 < P := by have := N.pos; omega
  have hθ_form : θ (Paper.form (massHalf (N := N) m)) = Paper.form (massOther (N := N) m) :=
    mirror_form_massHalf P hPpos hN2P hθ m
  have hθ_pow : ∀ k : ℕ, θ (Paper.form (massHalf (N := N) m) ^ k) =
      Paper.form (massOther (N := N) m) ^ k := by
    intro k
    induction k with
    | zero => simpa using hθ.one
    | succ k ih =>
      rw [pow_succ, hθ.mul, ih, hθ_form, pow_succ']
  have hθ_gauss : θ (gaussianOn (massHalf (N := N) m)) = gaussianOn (massOther (N := N) m) := by
    unfold gaussianOn
    rw [mirror_sum_finset hθ]
    apply Finset.sum_congr rfl; intro k _
    rw [hθ.smul, hθ_pow k]
    simp
  have hgauss_split : gaussian (m • onSpin chargeConj) =
      θ (gaussianOn (massHalf (N := N) m)) * gaussianOn (massHalf (N := N) m) := by
    rw [hθ_gauss, gaussianOn_mul, add_comm, massHalf_add_massOther]
    rfl
  obtain ⟨k, s, Y, hY, hΦeq⟩ := hΦ
  refine ⟨k, s, fun a i => gaussianOn (massHalf (N := N) m) * Y a i, ?_, ?_⟩
  · intro a i
    refine ⟨mul_mem (gaussian_massHalf_mem m) (hY a i).1, ?_⟩
    have hpar1 : OfParity 1 (gaussianOn (massHalf (N := N) m)) := by
      unfold OfParity; rw [involute_eq_grassParity, grassParity_gaussianOn]; simp
    simpa using ofParity_mul hpar1 (hY a i).2
  · intro i j
    dsimp only
    rw [hΦeq i j, hgauss_split, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [hθ.mul]
    have hc1 := gaussianOn_comm (massOther (N := N) m) (θ (Y a i))
    rw [← hθ_gauss] at hc1
    have hc2 := gaussianOn_comm (massHalf (N := N) m) (θ (Y a i))
    calc
      θ (gaussianOn (massHalf m)) * gaussianOn (massHalf m) * (θ (Y a i) * Y a j)
          = θ (gaussianOn (massHalf m)) * (gaussianOn (massHalf m) * θ (Y a i)) * Y a j := by
            simp only [mul_assoc]
      _ = (θ (gaussianOn (massHalf m)) * θ (Y a i)) * (gaussianOn (massHalf m) * Y a j) := by
            rw [hc2]; simp only [mul_assoc]
      _ = θ (Y a i) * θ (gaussianOn (massHalf m)) * (gaussianOn (massHalf m) * Y a j) := by
            rw [hc1]

end MassGramProof

/-! ## 4. Clause `(L5) BerezinGram` -/

section BerezinGramProof

variable {N : ℕ+}

abbrev HalfComp (N : ℕ+) := {p : Component N // isHalfSite p.1}

def inclHalf : Grass (HalfComp N) →ₐ[ℂ] Grassmann N :=
  ExteriorAlgebra.map
    { toFun := fun v p => if h : isHalfSite p.1 then v ⟨p, h⟩ else 0
      map_add' := fun u v => by
        ext p
        by_cases h : isHalfSite p.1 <;> simp [h]
      map_smul' := fun c v => by
        ext p
        by_cases h : isHalfSite p.1 <;> simp [h] }

def projHalf : Grassmann N →ₐ[ℂ] Grass (HalfComp N) :=
  ExteriorAlgebra.map
    { toFun := fun v p => v p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma inclHalf_gen (p : HalfComp N) :
    inclHalf (gen p) = gluino p.1 := by
  unfold inclHalf gluino Paper.gen
  rw [ExteriorAlgebra.map_apply_ι]
  congr 1; ext q
  change (if h : isHalfSite q.1 then (Pi.single p (1 : ℂ) : HalfComp N → ℂ) ⟨q, h⟩ else 0) = _
  by_cases hq : isHalfSite q.1
  · rw [dif_pos hq]
    by_cases hpq : q = p.1
    · subst hpq; simp
    · simp [hpq, show (⟨q, hq⟩ : HalfComp N) ≠ p from fun h => hpq (congrArg Subtype.val h)]
  · rw [dif_neg hq]
    have hne : q ≠ p.1 := fun h => hq (h ▸ p.2)
    simp [hne]

private lemma projHalf_gluino (p : Component N) :
    projHalf (gluino p) = if h : isHalfSite p.1 then gen ⟨p, h⟩ else 0 := by
  unfold projHalf gluino Paper.gen
  rw [ExteriorAlgebra.map_apply_ι]
  by_cases hp : isHalfSite p.1
  · rw [dif_pos hp]; congr 1; ext ⟨q, hq⟩
    simp [Pi.single_apply]
  · rw [dif_neg hp]
    have hz : (fun q : HalfComp N => (Pi.single p (1 : ℂ) : Component N → ℂ) q.1) = 0 := by
      ext ⟨q, hq⟩
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      simp [hne]
    change ExteriorAlgebra.ι ℂ (fun q : HalfComp N => (Pi.single p (1 : ℂ) : Component N → ℂ) q.1) = 0
    rw [hz, map_zero]

private lemma inclHalf_projHalf {x : Grassmann N} (hx : x ∈ halfSites N) :
    inclHalf (projHalf x) = x := by
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · rintro g ⟨z, α, a, hz, rfl⟩
    have hz' : isHalfSite (z, α, a).1 := hz
    rw [projHalf_gluino, dif_pos hz', inclHalf_gen]
  · intro r; simp [AlgHom.commutes]
  · intro a b _ _ ha hb; simp [map_add, ha, hb]
  · intro a b _ _ ha hb; simp [map_mul, ha, hb]

private lemma inclHalf_grassParity (u : Grass (HalfComp N)) :
    grassParity (inclHalf u) = inclHalf (grassParity u) := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes]
  | ι v => simp [grassParity_ι, inclHalf, ExteriorAlgebra.map_apply_ι]
  | mul a b ha hb => simp [map_mul, ha, hb]
  | add a b ha hb => simp [map_add, ha, hb]

private lemma grassDeriv_inclHalf_mem (p : HalfComp N) (u : Grass (HalfComp N)) :
    grassDeriv p.1 (inclHalf u) = inclHalf (grassDeriv p u) := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes, grassDeriv_algebraMap]
  | ι v =>
    unfold inclHalf
    rw [ExteriorAlgebra.map_apply_ι, grassDeriv_ι, grassDeriv_ι, AlgHom.commutes]
    simp [p.2]
  | mul a b ha hb =>
    rw [map_mul, grassDeriv_mul, grassDeriv_mul, map_add, map_mul, map_mul,
      ha, hb, inclHalf_grassParity]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb]

private lemma grassDeriv_inclHalf_not_mem (p : Component N) (hp : ¬ isHalfSite p.1)
    (u : Grass (HalfComp N)) :
    grassDeriv p (inclHalf u) = 0 := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r => simp [AlgHom.commutes, grassDeriv_algebraMap]
  | ι v =>
    unfold inclHalf
    rw [ExteriorAlgebra.map_apply_ι, grassDeriv_ι]
    simp [hp]
  | mul a b ha hb =>
    rw [map_mul, grassDeriv_mul, ha, hb, mul_zero, zero_mul, add_zero]
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, add_zero]

private lemma grassDeriv_mirror_inclHalf_mem (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (p : HalfComp N) (u : Grass (HalfComp N)) :
    grassDeriv p.1 (θ (inclHalf u)) = 0 := by
  induction u using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one, map_smul,
      grassDeriv_one, smul_zero]
  | ι v =>
    have hv : v = ∑ q : HalfComp N, v q • (Pi.single q 1 : HalfComp N → ℂ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, mirror_sum_finset hθ, map_sum]
    apply Finset.sum_eq_zero; intro q _
    rw [map_smul, map_smul, hθ.smul, map_smul]
    change conj (v q) • grassDeriv p.1 (θ (inclHalf (gen q))) = 0
    rw [inclHalf_gen, hθ.gluino, map_sum]
    have hz : ∑ β : Fin 4,
        grassDeriv p.1 ((-(chargeConj * gamma 3) β q.1.2.1) •
          gluino (mirrorGluinoSite q.1.1, β, q.1.2.2)) = 0 := by
      apply Finset.sum_eq_zero; intro β _
      rw [map_smul]
      change (-(chargeConj * gamma 3) β q.1.2.1) •
        grassDeriv p.1 (gen (mirrorGluinoSite q.1.1, β, q.1.2.2)) = 0
      rw [grassDeriv_gen]
      have hne : (mirrorGluinoSite q.1.1, β, q.1.2.2) ≠ p.1 := by
        intro h
        have hsite : mirrorGluinoSite q.1.1 = p.1.1 := congrArg Prod.fst h
        have h1 := (isHalfSite_mirror_iff P hP hN q.1.1).mp (hsite ▸ p.2)
        exact h1 q.2
      simp [hne]
    rw [hz, smul_zero]
  | mul a b ha hb =>
    rw [map_mul, hθ.mul, grassDeriv_mul, ha, hb, mul_zero, zero_mul, add_zero]
  | add a b ha hb =>
    rw [map_add, hθ.add, map_add, ha, hb, add_zero]

private lemma mirror_inclHalf_grassDeriv (P : ℕ) (_hP : 0 < P) (_hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (p : HalfComp N) (u : Grass (HalfComp N)) :
    θ (inclHalf (grassDeriv p u)) =
      -(∑ β : Fin 4, mirrorSpin β p.1.2.1 •
        grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2) (θ (inclHalf (grassParity u)))) := by
  let D : Grassmann N →ₗ[ℂ] Grassmann N :=
    ∑ β : Fin 4, mirrorSpin β p.1.2.1 • grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2)
  have hD_apply : ∀ w : Grassmann N,
      D w = ∑ β : Fin 4, mirrorSpin β p.1.2.1 •
        grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2) w := fun w => by
    simp [D, LinearMap.sum_apply, LinearMap.smul_apply]
  have hD_mul : ∀ x y : Grassmann N, D (x * y) = grassParity x * D y + D x * y := by
    intro x y
    simp only [hD_apply, grassDeriv_mul, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
      Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hD_gen : ∀ q : HalfComp N, D (θ (inclHalf (gen q))) = if q = p then 1 else 0 := by
    intro q
    rw [hD_apply, inclHalf_gen, hθ.gluino]
    have hterm : ∀ β : Fin 4,
        grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2)
          (∑ γ : Fin 4, (-(chargeConj * gamma 3) γ q.1.2.1) •
            gluino (mirrorGluinoSite q.1.1, γ, q.1.2.2)) =
        if q.1.1 = p.1.1 ∧ q.1.2.2 = p.1.2.2 then
          algebraMap ℂ (Grassmann N) (mirrorSpin β q.1.2.1) else 0 := by
      intro β
      rw [map_sum]
      by_cases hsc : q.1.1 = p.1.1 ∧ q.1.2.2 = p.1.2.2
      · rw [if_pos hsc, Finset.sum_eq_single β]
        · rw [map_smul]
          change mirrorSpin β q.1.2.1 •
            grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2)
              (gen (mirrorGluinoSite q.1.1, β, q.1.2.2)) = _
          rw [grassDeriv_gen, if_pos (by simp [hsc.1, hsc.2]), Algebra.algebraMap_eq_smul_one]
        · intro γ _ hγ
          rw [map_smul]
          change mirrorSpin γ q.1.2.1 •
            grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2)
              (gen (mirrorGluinoSite q.1.1, γ, q.1.2.2)) = 0
          rw [grassDeriv_gen, if_neg (by intro h; exact hγ (congrArg (fun z => z.2.1) h)), smul_zero]
        · simp
      · rw [if_neg hsc]
        apply Finset.sum_eq_zero; intro γ _
        rw [map_smul]
        change mirrorSpin γ q.1.2.1 •
          grassDeriv (mirrorGluinoSite p.1.1, β, p.1.2.2)
            (gen (mirrorGluinoSite q.1.1, γ, q.1.2.2)) = 0
        rw [grassDeriv_gen, if_neg (by
          intro h
          apply hsc
          refine ⟨?_, congrArg (fun z => z.2.2) h⟩
          have hs := congrArg Prod.fst h
          have hs' := congrArg mirrorGluinoSite hs
          simpa only [mirrorGluinoSite_involutive] using hs'), smul_zero]
    simp_rw [hterm]
    by_cases hsc : q.1.1 = p.1.1 ∧ q.1.2.2 = p.1.2.2
    · simp only [if_pos hsc]
      have hsq : (∑ β : Fin 4, mirrorSpin β p.1.2.1 •
          algebraMap ℂ (Grassmann N) (mirrorSpin β q.1.2.1)) =
          algebraMap ℂ (Grassmann N) ((mirrorSpin * mirrorSpin) p.1.2.1 q.1.2.1) := by
        rw [Matrix.mul_apply, map_sum]
        apply Finset.sum_congr rfl; intro β _
        rw [Algebra.smul_def, ← map_mul]
        congr 1
        have htr := congrFun (congrFun mirrorSpin_transpose p.1.2.1) β
        simp only [Matrix.transpose_apply] at htr
        rw [htr]
      rw [hsq, mirrorSpin_sq, Matrix.one_apply]
      by_cases hsp : p.1.2.1 = q.1.2.1
      · have hqp : q = p := Subtype.ext (Prod.ext hsc.1 (Prod.ext hsp.symm hsc.2))
        simp [hsp, hqp]
      · have hqp : q ≠ p := fun h => hsp (congrArg (fun z : HalfComp N => z.1.2.1) h.symm)
        simp [hsp, hqp]
    · simp only [if_neg hsc, smul_zero, Finset.sum_const_zero]
      have hqp : q ≠ p := fun h => hsc ⟨congrArg (fun z : HalfComp N => z.1.1) h,
        congrArg (fun z : HalfComp N => z.1.2.2) h⟩
      simp [hqp]
  change θ (inclHalf (grassDeriv p u)) = -D (θ (inclHalf (grassParity u)))
  induction u using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [grassDeriv_algebraMap, map_zero, show θ 0 = 0 by simpa using hθ.smul 0 0,
      AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hθ.smul, hθ.one,
      map_smul, hD_apply]
    simp [grassDeriv_one]
  | ι v =>
    have hv : v = ∑ q : HalfComp N, v q • (Pi.single q 1 : HalfComp N → ℂ) := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum, map_sum, map_sum, mirror_sum_finset hθ]
    rw [map_sum, map_sum, mirror_sum_finset hθ, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro q _
    rw [map_smul, map_smul, map_smul, hθ.smul, map_smul, map_smul, hθ.smul, map_smul]
    change conj (v q) • θ (inclHalf (grassDeriv p (gen q))) =
      -(conj (v q) • D (θ (inclHalf (grassParity (gen q)))))
    rw [grassDeriv_gen, grassParity_gen, map_neg, show θ (-inclHalf (gen q)) = -θ (inclHalf (gen q)) by
      simpa using hθ.smul (-1 : ℂ) (inclHalf (gen q)), map_neg, hD_gen q, smul_neg, neg_neg]
    by_cases hqp : q = p
    · subst hqp; simp [hθ.one]
    · simp [hqp, show θ 0 = 0 by simpa using hθ.smul 0 0]
  | mul a b ha hb =>
    rw [grassDeriv_mul, map_add, map_mul, map_mul, hθ.add, hθ.mul, hθ.mul,
      map_mul, map_mul, hθ.mul, hD_mul, neg_add, ha, hb]
    rw [← inclHalf_grassParity b, ← mirror_grassParity hθ, grassParity_involutive]
    rw [add_comm, mul_neg, neg_mul]
  | add a b ha hb =>
    rw [map_add, map_add, hθ.add, map_add, map_add, hθ.add, map_add, neg_add, ha, hb]

private lemma berezin_mirror_inclHalf_factor (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    (u v : Grass (HalfComp N)) :
    berezin (θ (inclHalf u) * inclHalf v) =
      berezin (θ (inclHalf (topForm (HalfComp N))) * inclHalf (topForm (HalfComp N))) *
        conj (berezinOn u) * berezinOn v := by
  have hright : ∀ (u' v' : Grass (HalfComp N)),
      berezin (θ (inclHalf u') * inclHalf v') =
        berezin (θ (inclHalf u') * inclHalf (topForm (HalfComp N))) * berezinOn v' := by
    intro u'
    let Ψ : Grass (HalfComp N) →ₗ[ℂ] ℂ :=
      { toFun := fun w => berezin (θ (inclHalf u') * inclHalf w)
        map_add' := fun a b => by simp [map_add, mul_add]
        map_smul' := fun c a => by simp [map_smul] }
    refine functional_eq_smul_berezinOn Ψ (fun p w => ?_)
    change berezin (θ (inclHalf u') * inclHalf (grassDeriv p w)) = 0
    have h1 := grassDeriv_mul p.1 (θ (inclHalf (grassParity u'))) (inclHalf w)
    have hpar_eq : grassParity (θ (inclHalf (grassParity u'))) = θ (inclHalf u') := by
      rw [mirror_grassParity hθ, ← inclHalf_grassParity, grassParity_involutive]
    rw [hpar_eq, grassDeriv_mirror_inclHalf_mem P hP hN hθ p (grassParity u'), zero_mul, add_zero,
      grassDeriv_inclHalf_mem p w] at h1
    rw [← h1]
    exact berezinOn_grassDeriv_eq_zero p.1 _
  have hleft : ∀ u' : Grass (HalfComp N),
      berezin (θ (inclHalf u') * inclHalf (topForm (HalfComp N))) =
        berezin (θ (inclHalf (topForm (HalfComp N))) * inclHalf (topForm (HalfComp N))) *
          conj (berezinOn u') := by
    let Φ : Grass (HalfComp N) →ₗ[ℂ] ℂ :=
      { toFun := fun w => conj (berezin (θ (inclHalf w) * inclHalf (topForm (HalfComp N))))
        map_add' := fun a b => by simp [map_add, hθ.add, add_mul]
        map_smul' := fun c a => by simp [map_smul, hθ.smul] }
    have hΦ : ∀ (p : HalfComp N) (w : Grass (HalfComp N)), Φ (grassDeriv p w) = 0 := by
      intro p w
      change conj (berezin (θ (inclHalf (grassDeriv p w)) * inclHalf (topForm (HalfComp N)))) = 0
      rw [mirror_inclHalf_grassDeriv P hP hN hθ p w, neg_mul, map_neg, map_neg]
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, neg_eq_zero]
      apply Finset.sum_eq_zero; intro β _
      have hp_not : ¬ isHalfSite (mirrorGluinoSite p.1.1) := by
        rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr p.2
      have h1 := grassDeriv_mul (mirrorGluinoSite p.1.1, β, p.1.2.2)
        (θ (inclHalf (grassParity w))) (inclHalf (topForm (HalfComp N)))
      rw [grassDeriv_inclHalf_not_mem _ hp_not, mul_zero, zero_add] at h1
      rw [← h1]
      change conj (mirrorSpin β p.1.2.1 • berezinOn (grassDeriv _ _)) = 0
      rw [berezinOn_grassDeriv_eq_zero, smul_zero, map_zero]
    intro u'
    have hu := functional_eq_smul_berezinOn Φ hΦ u'
    have hc := congrArg conj hu
    simpa [Φ] using hc
  rw [hright u v, hleft u]

private lemma berezin_top_real_ne_zero (P : ℕ) (hP : 0 < P) (hN : N.val = 2 * P)
    {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ) :
    ∃ κ : ℝ, κ ≠ 0 ∧
      berezin (θ (inclHalf (topForm (HalfComp N))) * inclHalf (topForm (HalfComp N))) = (κ : ℂ) := by
  let eH := Fintype.equivFin (HalfComp N)
  let m := Fintype.card (HalfComp N)
  let S : FieldOp N := Matrix.of fun p q =>
    if isHalfSite p.1 then (if p = q then 1 else 0)
    else if q.1 = p.1 ∧ q.2.2 = p.2.2 then mirrorSpin q.2.1 p.2.1 else 0
  have hS_sq : S * S = 1 := by
    ext ⟨x, α, a⟩ ⟨y, β, b⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hx : isHalfSite x
    · rw [Finset.sum_eq_single (x, α, a)]
      · simp [S, hx]
      · intro r _ hr; simp [S, hx, Ne.symm hr]
      · simp
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type]
        have hsum : (∑ γ : Fin 4, ∑ c : Fin 3, S (x, α, a) (x, γ, c) * S (x, γ, c) (y, β, b)) =
            if y = x ∧ b = a then (mirrorSpin * mirrorSpin) β α else 0 := by
          by_cases hxy : y = x ∧ b = a
          · rw [if_pos hxy, Matrix.mul_apply]
            apply Finset.sum_congr rfl; intro γ _
            rw [Finset.sum_eq_single a]
            · simp [S, hx, hxy.1, hxy.2, mul_comm]
            · intro c _ hc; simp [S, hx, hc]
            · simp
          · rw [if_neg hxy]
            apply Finset.sum_eq_zero; intro γ _
            apply Finset.sum_eq_zero; intro c _
            by_cases hca : c = a
            · subst hca; simp [S, hx, hxy]
            · simp [S, hx, hca]
        rw [hsum, mirrorSpin_sq, Matrix.one_apply]
        by_cases h : (x, α, a) = (y, β, b)
        · cases h; simp
        · simp only [h, ↓reduceIte]
          split_ifs with hxy hba
          · exfalso; exact h (Prod.ext hxy.1.symm (Prod.ext hba.symm hxy.2.symm))
          · rfl
          · rfl
      · intro z _ hz
        apply Finset.sum_eq_zero; intro ⟨γ, c⟩ _
        simp [S, hx, hz]
      · simp
  have hS_real : ∀ p q, ((S p q).re : ℂ) = S p q := by
    intro p q
    simp only [S, Matrix.of_apply]
    split_ifs
    · simp
    · simp
    · have h := mirrorSpin_real_entries q.2.1 p.2.1
      rw [Complex.star_def, Complex.conj_eq_iff_re] at h
      exact h
    · simp
  let S_re : Matrix (Component N) (Component N) ℝ := Matrix.of fun p q => (S p q).re
  have hS_map : S = S_re.map Complex.ofReal := by ext p q; exact (hS_real p q).symm
  have hS_re_sq : S_re * S_re = 1 := by
    have h := hS_sq
    rw [hS_map] at h
    ext p q
    have hpq := congrFun (congrFun h p) q
    apply Complex.ofReal_injective
    simpa [Matrix.mul_apply, Matrix.one_apply, S_re, apply_ite] using hpq
  have hdetS_sq : Matrix.det S_re * Matrix.det S_re = 1 := by
    rw [← Matrix.det_mul, hS_re_sq, Matrix.det_one]
  have hdetS_ne : Matrix.det S_re ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hdetS_sq; exact zero_ne_one hdetS_sq
  have hdetS : Matrix.det S = ((Matrix.det S_re : ℝ) : ℂ) := by
    rw [hS_map]
    exact (RingHom.map_det Complex.ofRealHom S_re).symm
  have hS_half : ∀ p : Component N, isHalfSite p.1 → subst S (gen p) = gen p := by
    intro p hp
    rw [subst_gen, Finset.sum_eq_single p]
    · simp [S, hp]
    · intro q _ hq; simp [S, hp, Ne.symm hq]
    · simp
  have hS_other : ∀ p : Component N, isHalfSite p.1 →
      subst S (gen (mirrorGluinoSite p.1, p.2.1, p.2.2)) = θ (gen p) := by
    intro ⟨x, α, a⟩ hp
    have hnot : ¬ isHalfSite (mirrorGluinoSite x) := by
      rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr hp
    change subst S (gen (mirrorGluinoSite x, α, a)) = θ (gluino (x, α, a))
    rw [subst_gen, hθ.gluino, Fintype.sum_prod_type, Finset.sum_eq_single (mirrorGluinoSite x)]
    · rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro β _
      rw [Finset.sum_eq_single a]
      · simp [S, hnot, mirrorSpin]; rfl
      · intro b _ hb; simp [S, hnot, hb]
      · simp
    · intro y _ hy
      apply Finset.sum_eq_zero; intro ⟨β, b⟩ _
      simp [S, hnot, hy]
    · simp
  let eComp : Component N ≃ HalfComp N ⊕ HalfComp N :=
    { toFun := fun p =>
        if h : isHalfSite p.1 then Sum.inr ⟨p, h⟩
        else Sum.inl ⟨(mirrorGluinoSite p.1, p.2.1, p.2.2),
          (isHalfSite_mirror_iff P hP hN p.1).mpr h⟩
      invFun := fun s =>
        match s with
        | Sum.inl q => (mirrorGluinoSite q.1.1, q.1.2.1, q.1.2.2)
        | Sum.inr q => q.1
      left_inv := fun p => by
        by_cases h : isHalfSite p.1
        · simp [h]
        · simp [h, mirrorGluinoSite_involutive]
      right_inv := fun s => by
        rcases s with q | q
        · have hnot : ¬ isHalfSite (mirrorGluinoSite q.1.1) := by
            rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr q.2
          simp [hnot, mirrorGluinoSite_involutive]
        · simp [q.2] }
  have hcard : Fintype.card (Component N) = m + m := by
    rw [Fintype.card_congr eComp, Fintype.card_sum]
  let lH : List (Component N) := List.ofFn fun j : Fin m => (eH.symm j).1
  let lP : List (Component N) := lH.reverse.map fun p => (mirrorGluinoSite p.1, p.2.1, p.2.2)
  have htop_list : inclHalf (topForm (HalfComp N)) = (lH.map gen).prod := by
    unfold topForm inclHalf
    rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.ιMulti_apply]
    simp only [lH, List.map_ofFn]
    congr 1
    apply List.ext_getElem
    · simp [m]
    · intro i hi1 _
      simp only [List.getElem_ofFn, Function.comp_apply]
      change ExteriorAlgebra.ι ℂ _ = gen (eH.symm ⟨i, by simpa using hi1⟩).1
      unfold gen
      congr 1; ext q
      change (if h : isHalfSite q.1 then
        (Pi.single (eH.symm ⟨i, by simpa using hi1⟩) (1 : ℂ) : HalfComp N → ℂ) ⟨q, h⟩ else 0) = _
      by_cases hq : isHalfSite q.1
      · rw [dif_pos hq]
        by_cases heq : q = (eH.symm ⟨i, by simpa using hi1⟩).1
        · subst heq; simp
        · simp [heq,
            show (⟨q, hq⟩ : HalfComp N) ≠ eH.symm ⟨i, by simpa using hi1⟩ from
              fun h => heq (congrArg Subtype.val h)]
      · rw [dif_neg hq]
        have hne : q ≠ (eH.symm ⟨i, by simpa using hi1⟩).1 :=
          fun h => hq (h ▸ (eH.symm ⟨i, by simpa using hi1⟩).2)
        simp [hne]
  have hS_list_half : ∀ l : List (Component N), (∀ p ∈ l, isHalfSite p.1) →
      subst S (l.map gen).prod = (l.map gen).prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro hmem
      simp only [List.map_cons, List.prod_cons, map_mul]
      rw [hS_half p (hmem p (List.mem_cons_self ..)),
        ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
  have hS_list_other : ∀ l : List (Component N), (∀ p ∈ l, isHalfSite p.1) →
      subst S ((l.reverse.map fun p => (mirrorGluinoSite p.1, p.2.1, p.2.2)).map gen).prod =
        θ (l.map gen).prod := by
    intro l
    induction l with
    | nil => intro _; simp [hθ.one]
    | cons p l ih =>
      intro hmem
      rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, map_mul,
        List.map_cons (f := gen), List.prod_cons, hθ.mul]
      rw [ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
      congr 1
      simpa using hS_other p (hmem p (List.mem_cons_self ..))
  have hlH_mem : ∀ p ∈ lH, isHalfSite p.1 := by
    intro p hp
    simp only [lH, List.mem_ofFn] at hp
    obtain ⟨j, rfl⟩ := hp
    exact (eH.symm j).2
  have hS_lH : subst S (lH.map gen).prod = (lH.map gen).prod := hS_list_half lH hlH_mem
  have hS_lP : subst S (lP.map gen).prod = θ (lH.map gen).prod := hS_list_other lH hlH_mem
  let gPerm : Fin (m + m) → Component N := fun j =>
    if hlt : j.val < m then
      let q := eH.symm (Fin.rev ⟨j.val, hlt⟩)
      (mirrorGluinoSite q.1.1, q.1.2.1, q.1.2.2)
    else
      (eH.symm ⟨j.val - m, by omega⟩).1
  have hgPerm_inj : Function.Injective gPerm := by
    intro j₁ j₂ heq
    by_cases h₁ : j₁.val < m <;> by_cases h₂ : j₂.val < m
    · simp only [gPerm, dif_pos h₁, dif_pos h₂] at heq
      have h1 : (eH.symm (Fin.rev ⟨j₁.val, h₁⟩)).1 = (eH.symm (Fin.rev ⟨j₂.val, h₂⟩)).1 := by
        obtain ⟨hs, hsp⟩ := Prod.mk.inj heq
        obtain ⟨hα, ha⟩ := Prod.mk.inj hsp
        refine Prod.ext ?_ (Prod.ext hα ha)
        have hs' := congrArg mirrorGluinoSite hs
        simpa only [mirrorGluinoSite_involutive] using hs'
      have h2 := Fin.rev_injective (eH.symm.injective (Subtype.ext h1))
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h2)
    · simp only [gPerm, dif_pos h₁, dif_neg h₂] at heq
      exfalso
      have hs : mirrorGluinoSite (eH.symm (Fin.rev ⟨j₁.val, h₁⟩)).1.1 =
          (eH.symm ⟨j₂.val - m, by omega⟩).1.1 := congrArg Prod.fst heq
      have hnot : ¬ isHalfSite (mirrorGluinoSite (eH.symm (Fin.rev ⟨j₁.val, h₁⟩)).1.1) := by
        rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr (eH.symm (Fin.rev ⟨j₁.val, h₁⟩)).2
      exact hnot (hs.symm ▸ (eH.symm ⟨j₂.val - m, by omega⟩).2)
    · simp only [gPerm, dif_neg h₁, dif_pos h₂] at heq
      exfalso
      have hs : (eH.symm ⟨j₁.val - m, by omega⟩).1.1 =
          mirrorGluinoSite (eH.symm (Fin.rev ⟨j₂.val, h₂⟩)).1.1 := congrArg Prod.fst heq
      have hnot : ¬ isHalfSite (mirrorGluinoSite (eH.symm (Fin.rev ⟨j₂.val, h₂⟩)).1.1) := by
        rw [isHalfSite_mirror_iff P hP hN]; exact not_not.mpr (eH.symm (Fin.rev ⟨j₂.val, h₂⟩)).2
      exact hnot (hs ▸ (eH.symm ⟨j₁.val - m, by omega⟩).2)
    · simp only [gPerm, dif_neg h₁, dif_neg h₂] at heq
      have h2 := eH.symm.injective (Subtype.ext heq)
      have hv := congrArg Fin.val h2
      simp only at hv
      ext; omega
  let fPerm : Fin (Fintype.card (Component N)) → Component N := fun i => gPerm (finCongr hcard i)
  have hfPerm_inj : Function.Injective fPerm := hgPerm_inj.comp (finCongr hcard).injective
  have hlH_len : lH.length = m := List.length_ofFn
  have hlP_len : lP.length = m := by simp [lP, hlH_len]
  have hlist_eq : lP ++ lH = List.ofFn fPerm := by
    apply List.ext_getElem
    · simp only [List.length_append, List.length_ofFn, hlP_len, hlH_len, hcard]
    · intro i hi1 hi2
      rw [List.getElem_ofFn]
      have hfc : (finCongr hcard ⟨i, by simpa only [List.length_ofFn] using hi2⟩).val = i := rfl
      by_cases hlt : i < m
      · have hltP : i < lP.length := hlP_len.symm ▸ hlt
        rw [List.getElem_append_left hltP]
        have hlt' : (finCongr hcard ⟨i, by simpa only [List.length_ofFn] using hi2⟩).val < m := by omega
        have h1 : lP[i]'hltP =
            let q := eH.symm (Fin.rev ⟨i, hlt⟩)
            (mirrorGluinoSite q.1.1, q.1.2.1, q.1.2.2) := by
          simp only [lP, List.getElem_map, List.getElem_reverse, lH, List.getElem_ofFn,
            List.length_ofFn, Fin.rev]
          have hfin : (⟨m - 1 - i, by omega⟩ : Fin m) = ⟨m - (i + 1), by omega⟩ := by
            ext; dsimp only; omega
          rw [hfin]
        rw [h1]
        simp only [fPerm, gPerm, dif_pos hlt']
        have hfi : (⟨i, hlt⟩ : Fin m) =
            ⟨(finCongr hcard ⟨i, by simpa only [List.length_ofFn] using hi2⟩).val, hlt'⟩ :=
          Fin.ext hfc.symm
        rw [hfi]
      · have hgeP : lP.length ≤ i := by omega
        rw [List.getElem_append_right hgeP]
        have hlt' : ¬ (finCongr hcard ⟨i, by simpa only [List.length_ofFn] using hi2⟩).val < m := by omega
        have h1 : lH[i - lP.length]'(by omega) = (eH.symm ⟨i - m, by omega⟩).1 := by
          simp only [lH, List.getElem_ofFn, hlP_len]
        rw [h1]
        simp only [fPerm, gPerm, dif_neg hlt']
        have hfi : (⟨i - m, by omega⟩ : Fin m) =
            ⟨(finCongr hcard ⟨i, by simpa only [List.length_ofFn] using hi2⟩).val - m, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hfc])
        rw [hfi]
  have hprod_perm : (lP.map gen).prod * (lH.map gen).prod =
      ExteriorAlgebra.ιMulti ℂ (Fintype.card (Component N)) (fun i => Pi.single (fPerm i) 1) := by
    rw [← List.prod_append, ← List.map_append, hlist_eq, List.map_ofFn, ExteriorAlgebra.ιMulti_apply]
    rfl
  let eF : Fin (Fintype.card (Component N)) ≃ Component N :=
    Equiv.ofBijective fPerm ((Fintype.bijective_iff_injective_and_card fPerm).mpr ⟨hfPerm_inj, by simp⟩)
  let σ : Equiv.Perm (Fin (Fintype.card (Component N))) := eF.trans (Fintype.equivFin (Component N))
  have hι_top : ExteriorAlgebra.ιMulti ℂ (Fintype.card (Component N)) (fun i => Pi.single (fPerm i) 1) =
      (Equiv.Perm.sign σ : ℤ) • topForm (Component N) := by
    have hfσ : (fun i => (Pi.single (fPerm i) (1 : ℂ) : Component N → ℂ)) =
        (fun j => Pi.single ((Fintype.equivFin (Component N)).symm j) 1) ∘ σ := by
      funext i
      change Pi.single (eF i) 1 =
        Pi.single ((Fintype.equivFin (Component N)).symm (Fintype.equivFin (Component N) (eF i))) 1
      simp
    rw [hfσ]
    exact (ExteriorAlgebra.ιMulti ℂ (Fintype.card (Component N))).map_perm _ σ
  have hber_eq : berezin (θ (inclHalf (topForm (HalfComp N))) * inclHalf (topForm (HalfComp N))) =
      (((Equiv.Perm.sign σ : ℤ) : ℝ) * Matrix.det S_re : ℝ) := by
    rw [htop_list, ← hS_lP, ← hS_lH, ← map_mul, hprod_perm, hι_top, map_zsmul]
    change berezinOn ((Equiv.Perm.sign σ : ℤ) • subst S (topForm (Component N))) = _
    rw [map_zsmul, berezin_subst, berezinOn_topForm, mul_one, hdetS]
    simp [zsmul_eq_mul]
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℝ) * Matrix.det S_re, ?_, hber_eq⟩
  exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdetS_ne

/-- **(L5) `BerezinGram`**: the Berezin integral of `Φ i j * (θ (X i) * X j)` over a Gram
family `Φ` and past/half observables `X` is a nonnegative real multiple of a nonzero real `κ`. -/
theorem berezinGram_proved : BerezinGram := by
  intro N θ hN hθ
  obtain ⟨P, hP2⟩ := hN
  have hN2P : N.val = 2 * P := by omega
  have hPpos : 0 < P := by have := N.pos; omega
  obtain ⟨κ, hκ0, hκeq⟩ := berezin_top_real_ne_zero P hPpos hN2P hθ
  refine ⟨κ, hκ0, ?_⟩
  intro ι _ Φ X hΦ hX
  obtain ⟨k, s, Y, hY, hΦeq⟩ := hΦ
  have hcard_even : Even (Fintype.card (Component N)) := by
    refine ⟨6 * Fintype.card (Lattice N), ?_⟩
    change Fintype.card (Lattice N × Fin 4 × Fin 3) = _
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  let Xe : ι → Grassmann N := fun i => evenPart (X i)
  let Xo : ι → Grassmann N := fun i => oddPart (X i)
  have hXe_mem : ∀ i, Xe i ∈ halfSites N := fun i =>
    Subalgebra.smul_mem _ (add_mem (hX i) (grassParity_mem_halfSites (hX i))) _
  have hXo_mem : ∀ i, Xo i ∈ halfSites N := fun i =>
    Subalgebra.smul_mem _ (sub_mem (hX i) (grassParity_mem_halfSites (hX i))) _
  have hsingle : ∀ (a : Fin k) (p : ℤˣ) (W : ι → Grassmann N),
      (∀ i, W i ∈ halfSites N ∧ OfParity p (W i)) →
      ∑ i : ι, ∑ j : ι, berezin (θ (Y a i) * Y a j * (θ (W i) * W j)) =
        (κ : ℂ) * ((‖berezinOn (projHalf (∑ i : ι, W i * Y a i))‖ ^ 2 : ℝ) : ℂ) := by
    intro a p W hW
    have hcomm_term : ∀ i j : ι,
        θ (Y a i) * Y a j * (θ (W i) * W j) =
          θ (W i * Y a i) * (W j * Y a j) := by
      intro i j
      have h1 := ofParity_mul_comm (hY a j).2 (mirror_ofParity hθ (hW i).2)
      have h2 := ofParity_mul_comm (hY a j).2 (hW j).2
      rw [hθ.mul]
      calc
        θ (Y a i) * Y a j * (θ (W i) * W j)
            = θ (Y a i) * (Y a j * θ (W i)) * W j := by simp only [mul_assoc]
        _ = θ (Y a i) * ((if s a = -1 ∧ p = -1 then (-1 : ℂ) else 1) • (θ (W i) * Y a j)) * W j := by
              rw [h1]
        _ = (if s a = -1 ∧ p = -1 then (-1 : ℂ) else 1) • (θ (Y a i) * θ (W i) * (Y a j * W j)) := by
              simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = (if s a = -1 ∧ p = -1 then (-1 : ℂ) else 1) •
              (θ (Y a i) * θ (W i) * ((if s a = -1 ∧ p = -1 then (-1 : ℂ) else 1) • (W j * Y a j))) := by
              rw [h2]
        _ = θ (Y a i) * θ (W i) * (W j * Y a j) := by
              rw [mul_smul_comm, smul_smul]
              split_ifs <;> simp
    simp_rw [hcomm_term, ← map_sum]
    have hsum_eq : (∑ i : ι, ∑ j : ι, θ (W i * Y a i) * (W j * Y a j)) =
        θ (∑ i : ι, W i * Y a i) * (∑ j : ι, W j * Y a j) := by
      rw [mirror_sum_finset hθ, Finset.sum_mul_sum]
    rw [hsum_eq]
    have hZ_mem : (∑ i : ι, W i * Y a i) ∈ halfSites N :=
      Subalgebra.sum_mem _ fun i _ => mul_mem (hW i).1 (hY a i).1
    have hZ_eq : (∑ i : ι, W i * Y a i) = inclHalf (projHalf (∑ i : ι, W i * Y a i)) :=
      (inclHalf_projHalf hZ_mem).symm
    conv_lhs => rw [hZ_eq]
    rw [berezin_mirror_inclHalf_factor P hPpos hN2P hθ, hκeq, mul_assoc,
      mul_comm (conj _), Complex.mul_conj']
    push_cast; rfl
  have hcross_zero : ∀ (a : Fin k) (p q : ℤˣ) (hpq : p * q = -1)
      (U V : Grassmann N), OfParity p U → OfParity q V →
      ∀ i j, berezin (θ (Y a i) * Y a j * (θ U * V)) = 0 := by
    intro a p q hpq U V hU hV i j
    apply berezinOn_ofParity_neg_one hcard_even
    have hpar := ofParity_mul (ofParity_mul (mirror_ofParity hθ (hY a i).2) (hY a j).2)
      (ofParity_mul (mirror_ofParity hθ hU) hV)
    have hsq : s a * s a = 1 := by
      rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
    rwa [hsq, one_mul, hpq] at hpar
  let r : ℝ :=
    ∑ a : Fin k,
      (‖berezinOn (projHalf (∑ i : ι, Xe i * Y a i))‖ ^ 2 +
       ‖berezinOn (projHalf (∑ i : ι, Xo i * Y a i))‖ ^ 2)
  refine ⟨r, Finset.sum_nonneg fun a _ => add_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
  have hsplit_sum :
      (∑ i : ι, ∑ j : ι, berezin (Φ i j * (θ (X i) * X j))) =
      ∑ a : Fin k,
        ((∑ i : ι, ∑ j : ι, berezin (θ (Y a i) * Y a j * (θ (Xe i) * Xe j))) +
         (∑ i : ι, ∑ j : ι, berezin (θ (Y a i) * Y a j * (θ (Xo i) * Xo j)))) := by
    have h1 : ∀ i j : ι,
        berezin (Φ i j * (θ (X i) * X j)) =
        ∑ a : Fin k,
          (berezin (θ (Y a i) * Y a j * (θ (Xe i) * Xe j)) +
           berezin (θ (Y a i) * Y a j * (θ (Xo i) * Xo j))) := by
      intro i j
      rw [hΦeq i j, Finset.sum_mul, map_sum]
      apply Finset.sum_congr rfl; intro a _
      have hXi : X i = Xe i + Xo i := (evenPart_add_oddPart (X i)).symm
      have hXj : X j = Xe j + Xo j := (evenPart_add_oddPart (X j)).symm
      rw [hXi, hXj, hθ.add]
      simp only [add_mul, mul_add, map_add]
      rw [hcross_zero a 1 (-1) (by decide) (Xe i) (Xo j) (ofParity_evenPart _) (ofParity_oddPart _) i j,
          hcross_zero a (-1) 1 (by decide) (Xo i) (Xe j) (ofParity_oddPart _) (ofParity_evenPart _) i j]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    congr 1
    exact Finset.sum_comm
  rw [hsplit_sum]
  dsimp only [r]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [hsingle a 1 Xe (fun i => ⟨hXe_mem i, ofParity_evenPart (X i)⟩),
      hsingle a (-1) Xo (fun i => ⟨hXo_mem i, ofParity_oddPart (X i)⟩), mul_add]
  push_cast; rfl

end BerezinGramProof

end
end TargetAuxiliaryPositive

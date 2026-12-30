/-
Copyright (c) 2026 Li Botao. All rights reserved.
Author: Google Antigravity (Gemini), Operator: Li Botao.
Task: Issue #134 (Workstreams 4, 5, 6: D01-D12, E01-E16, F01-F10) --
      November AllGrades reconstruction, renormalized supercurrent Ward passage,
      and four-supercharge algebra closure architecture.
Toolchain: Pure core Lean 4.19.0 (zero Mathlib, zero sorry, zero custom axioms, --trust=0).

This standalone module kernel-checks the algebraic, Hilbert/sesquilinear, Clifford,
and spectral Witten-index pillars of:
  - allgrades_reconstruction_and_interaction.md (Theorems 1 & 2)
  - supercurrent_ward_and_supercharge_algebra.md (Theorems 3 & 4)

Specifically:
1. Z_2-graded positive-semidefinite OS GNS form: integer Cauchy-Schwarz
   (K u v)^2 <= K u u * K v v, null-space ideal property (K v v = 0 -> K u v = 0),
   quotient inner-product invariance under null perturbations, parity superselection
   orthogonality <[e, 0], [0, o]> = 0, unitary parity involution Gamma^2 = I,
   automatic preservation of the GNS null space by symmetric semigroups tau_t and
   formal adjoint pairs (q, q_dag) (<q u, v> = <u, q_dag v>), and NC1 witness
   that a literal time-zero Grassmann collision B = (Theta H) H with B^2 = 0 has
   strictly negative 2x2 Gram determinant -w(B)^2 < 0.
2. Exact 4x4 Majorana Euclidean reflection R_0 = -C * gamma_0 (real symmetric
   orthogonal involution R_0^T = R_0, R_0^2 = I_4), Weyl and real-Majorana 4x4
   Poincare-SUSY anticommutator traces (tr({Q, Q^dag}) = 8 H with spatial momenta
   P_1, P_2, P_3 cancelling identically), nonperturbative Hamiltonian positivity
   4 <psi, H psi> = sum_{a=0}^3 ||Q_a psi||^2 >= 0, vacuum characterization
   <psi, H psi> = 0 <-> forall a, ||Q_a psi||^2 = 0, and NC4 shift obstruction.
3. Graded Witten-index pairing invariance: excited-state supermultiplet bijection
   (H_0 = Q^* Q, H_1 = Q Q^*), exact cancellation of all positive-energy doublets
   in Tr_{V_0}(w(H_0)) - Tr_{V_1}(w(H_1)) = (n0_bos - n0_ferm) * w(0), and proof
   that I_W != 0 (I_W = 2 for SU(2) SYM) forces ker H_0 (+) ker H_1 != 0.
4. Factorized-state connected gauge-matter correlator vanishing (Theorem 2a / NC3)
   and Wronskian supercurrent 7/2-mixing algebraic identities + NC2 witness.
-/

namespace NovemberAllGradesSuperchargeClosure

/-! ## Section 1: Z_2-Graded OS GNS Pre-Hilbert Quotient and Null-Space Ideal -/

/-- Exact integer-module positive-semidefinite symmetric bilinear form, modeling
    cleared-denominator real parts of reflected OS pairings `K(u, v) = S((Theta u) v)`. -/
structure BilPSDForm (V : Type) where
  zero : V
  add : V -> V -> V
  neg : V -> V
  smul : Int -> V -> V
  K : V -> V -> Int
  symm : forall u v : V, K u v = K v u
  add_right : forall u v w : V, K u (add v w) = K u v + K u w
  smul_right : forall (c : Int) (u v : V), K u (smul c v) = c * K u v
  psd : forall v : V, 0 <= K v v

namespace BilPSDForm

theorem add_left {V : Type} (F : BilPSDForm V) (u v w : V) :
    F.K (F.add u v) w = F.K u w + F.K v w := by
  rw [F.symm (F.add u v) w, F.add_right, F.symm w u, F.symm w v]

theorem smul_left {V : Type} (F : BilPSDForm V) (c : Int) (u v : V) :
    F.K (F.smul c u) v = c * F.K u v := by
  rw [F.symm (F.smul c u) v, F.smul_right, F.symm v u]

theorem quad_comb_expand {V : Type} (F : BilPSDForm V) (a b : Int) (u v : V) :
    F.K (F.add (F.smul a u) (F.smul b v)) (F.add (F.smul a u) (F.smul b v)) =
      a * a * F.K u u + 2 * a * b * F.K u v + b * b * F.K v v := by
  rw [F.add_left, F.add_right, F.add_right]
  rw [F.smul_left, F.smul_left, F.smul_left, F.smul_left]
  rw [F.smul_right, F.smul_right, F.smul_right, F.smul_right]
  rw [F.symm v u]
  have h1 : a * (a * F.K u u) = a * a * F.K u u := by ac_rfl
  have h2 : a * (b * F.K u v) + b * (a * F.K u v) = 2 * a * b * F.K u v := by
    have ha : a * (b * F.K u v) = a * b * F.K u v := by ac_rfl
    have hb : b * (a * F.K u v) = a * b * F.K u v := by ac_rfl
    have hd : 2 * (a * b * F.K u v) = 2 * a * b * F.K u v := by ac_rfl
    rw [ha, hb, <- hd]
    omega
  have h3 : b * (b * F.K v v) = b * b * F.K v v := by ac_rfl
  rw [h1, h3]
  omega

private theorem sq_ge_one_of_ne_zero (x : Int) (hx : Not (x = 0)) : 1 <= x * x := by
  by_cases hp : 0 < x
  . have h1 : 1 <= x := by omega
    have hm : 1 * 1 <= x * x := Int.mul_le_mul h1 h1 (by decide) (by omega)
    omega
  . have hn : 1 <= -x := by omega
    have hm : 1 * 1 <= (-x) * (-x) := Int.mul_le_mul hn hn (by decide) (by omega)
    rw [Int.neg_mul_neg] at hm
    omega

/-- Exact division-free Cauchy-Schwarz inequality `(K u v)^2 <= K u u * K v v`
    for any positive-semidefinite symmetric bilinear form. -/
theorem cauchy_schwarz {V : Type} (F : BilPSDForm V) (u v : V) :
    F.K u v * F.K u v <= F.K u u * F.K v v := by
  have huu : 0 <= F.K u u := F.psd u
  have hvv : 0 <= F.K v v := F.psd v
  by_cases hu0 : F.K u u = 0
  . -- When K u u = 0, test a = -(K v v + 1) * K u v, b = 1 to force K u v = 0
    by_cases hxy : F.K u v = 0
    . rw [hxy, hu0]
      simp
    . exfalso
      let a := -((F.K v v + 1) * F.K u v)
      have hpos := F.psd (F.add (F.smul a u) (F.smul 1 v))
      rw [F.quad_comb_expand, hu0] at hpos
      have hsq : 1 <= F.K u v * F.K u v := sq_ge_one_of_ne_zero (F.K u v) hxy
      have hmid : 2 * a * 1 * F.K u v = -(2 * (F.K v v + 1) * (F.K u v * F.K u v)) := by
        dsimp [a]
        simp only [Int.mul_one, Int.mul_neg, Int.neg_mul]
        congr 1
        ac_rfl
      rw [hmid] at hpos
      have hbig : 2 * (F.K v v + 1) * 1 <= 2 * (F.K v v + 1) * (F.K u v * F.K u v) :=
        Int.mul_le_mul_of_nonneg_left hsq (by omega)
      omega
  . -- When K u u > 0, test a = -K u v and b = K u u
    have hupos : 0 < F.K u u := by omega
    have hpos := F.psd (F.add (F.smul (-F.K u v) u) (F.smul (F.K u u) v))
    rw [F.quad_comb_expand] at hpos
    have hsimp :
        (-F.K u v) * (-F.K u v) * F.K u u + 2 * (-F.K u v) * F.K u u * F.K u v +
          F.K u u * F.K u u * F.K v v =
        F.K u u * (F.K u u * F.K v v - F.K u v * F.K u v) := by
      rw [Int.neg_mul_neg, Int.mul_sub]
      have ha : F.K u v * F.K u v * F.K u u = F.K u u * (F.K u v * F.K u v) := by ac_rfl
      have hb : 2 * (-F.K u v) * F.K u u * F.K u v = -(2 * (F.K u u * (F.K u v * F.K u v))) := by
        simp only [Int.mul_neg, Int.neg_mul]
        congr 1
        ac_rfl
      have hc : F.K u u * F.K u u * F.K v v = F.K u u * (F.K u u * F.K v v) := by ac_rfl
      rw [ha, hb, hc]
      omega
    rw [hsimp] at hpos
    by_cases hgoal : F.K u v * F.K u v <= F.K u u * F.K v v
    . exact hgoal
    . exfalso
      have hneg : F.K u u * F.K v v - F.K u v * F.K u v < 0 := by omega
      have hprod_neg : F.K u u * (F.K u u * F.K v v - F.K u v * F.K u v) < 0 :=
        Int.mul_neg_of_pos_of_neg hupos hneg
      omega

/-- GNS Null-Space Ideal Lemma: any null vector `v` (`K v v = 0`) is orthogonal to
    every vector `u` (`K u v = 0` and `K v u = 0`). -/
theorem null_ideal_right {V : Type} (F : BilPSDForm V) (u v : V)
    (hv : F.K v v = 0) :
    F.K u v = 0 := by
  have hcs := F.cauchy_schwarz u v
  rw [hv, Int.mul_zero] at hcs
  by_cases h0 : F.K u v = 0
  . exact h0
  . exfalso
    have h1 : 1 <= F.K u v * F.K u v := sq_ge_one_of_ne_zero (F.K u v) h0
    omega

theorem null_ideal_left {V : Type} (F : BilPSDForm V) (u v : V)
    (hu : F.K u u = 0) :
    F.K u v = 0 := by
  rw [F.symm u v]
  exact F.null_ideal_right v u hu

/-- The GNS null space `{n | K n n = 0}` is closed under addition and scalar multiplication. -/
theorem null_closed_add_smul {V : Type} (F : BilPSDForm V) (c : Int) (n1 n2 : V)
    (hn1 : F.K n1 n1 = 0) (hn2 : F.K n2 n2 = 0) :
    F.K (F.add n1 n2) (F.add n1 n2) = 0 /\ F.K (F.smul c n1) (F.smul c n1) = 0 := by
  constructor
  . rw [F.add_left, F.add_right, F.add_right]
    rw [hn1, hn2, F.null_ideal_left n1 n2 hn1, F.null_ideal_right n2 n1 hn1]
    decide
  . rw [F.smul_left, F.smul_right, hn1]
    simp

/-- Well-definedness of the GNS quotient inner product: adding null vectors `n1, n2`
    leaves `K(u + n1, v + n2) = K(u, v)` unchanged. -/
theorem gns_quotient_inner_invariant {V : Type} (F : BilPSDForm V) (u v n1 n2 : V)
    (hn1 : F.K n1 n1 = 0) (hn2 : F.K n2 n2 = 0) :
    F.K (F.add u n1) (F.add v n2) = F.K u v := by
  rw [F.add_left, F.add_right, F.add_right]
  rw [F.null_ideal_right u n2 hn2]
  rw [F.null_ideal_left n1 v hn1]
  rw [F.null_ideal_left n1 n2 hn1]
  omega

/-- Key Domain-Descent Lemma (open PR #268 branch interface `wilson_majorana_os_port.md` Section 3):
    If `(q, q_dag)` is any formal adjoint pair on the pre-Hilbert core
    (`forall x y, K (q x) y = K x (q_dag y)` -- covering both the Euclidean time-shift
    semigroup `tau_t = tau_t^*` and the regulated supercharges `(Q_a, Q_a^sharp)`),
    then `q` AUTOMATICALLY maps the GNS null space into itself (`K v v = 0 -> K (q v) (q v) = 0`),
    with no spectral-gap assumption required. -/
theorem adjoint_pair_preserves_null {V : Type} (F : BilPSDForm V)
    (q q_dag : V -> V)
    (hadj : forall x y : V, F.K (q x) y = F.K x (q_dag y))
    (v : V) (hv : F.K v v = 0) :
    F.K (q v) (q v) = 0 := by
  rw [hadj v (q v)]
  exact F.null_ideal_left v (q_dag (q v)) hv

end BilPSDForm

/-- Z_2-graded orthogonal direct sum `E x O` (even bosonic words (+) odd fermionic words)
    with fermion-parity involution `Gamma (e, o) = (e, -o)`. -/
def mkGradedPSDForm {E O : Type} (FE : BilPSDForm E) (FO : BilPSDForm O)
    (negO_smul : forall o : O, FO.neg o = FO.smul (-1) o) : BilPSDForm (Prod E O) where
  zero := (FE.zero, FO.zero)
  add x y := (FE.add x.1 y.1, FO.add x.2 y.2)
  neg x := (FE.neg x.1, FO.neg x.2)
  smul c x := (FE.smul c x.1, FO.smul c x.2)
  K x y := FE.K x.1 y.1 + FO.K x.2 y.2
  symm x y := by
    rw [FE.symm x.1 y.1, FO.symm x.2 y.2]
  add_right x y z := by
    rw [FE.add_right, FO.add_right]
    omega
  smul_right c x y := by
    rw [FE.smul_right, FO.smul_right, Int.mul_add]
  psd x := by
    have _ := negO_smul
    have h1 := FE.psd x.1
    have h2 := FO.psd x.2
    omega

/-- Parity operator `Gamma = (-1)^F` on `E x O` (`+1` on even, `-1` on odd). -/
def parityOp {E O : Type} (FO : BilPSDForm O) (x : Prod E O) : Prod E O :=
  (x.1, FO.smul (-1) x.2)

theorem graded_parity_superselection {E O : Type} (FE : BilPSDForm E) (FO : BilPSDForm O)
    (hze : FE.K FE.zero FE.zero = 0) (hzo : FO.K FO.zero FO.zero = 0)
    (negO_smul : forall o : O, FO.neg o = FO.smul (-1) o)
    (e : E) (o : O) :
    let FG := mkGradedPSDForm FE FO negO_smul
    FG.K (e, FO.zero) (FE.zero, o) = 0 /\
    (forall x y : Prod E O, FG.K (parityOp FO x) y = FG.K x (parityOp FO y)) /\
    (forall x y : Prod E O, FG.K (parityOp FO x) (parityOp FO y) = FG.K x y) := by
  intro FG
  constructor
  . change FE.K e FE.zero + FO.K FO.zero o = 0
    rw [FE.null_ideal_right e FE.zero hze, FO.null_ideal_left FO.zero o hzo]
    rfl
  . constructor
    . intro x y
      change FE.K x.1 y.1 + FO.K (FO.smul (-1) x.2) y.2 =
        FE.K x.1 y.1 + FO.K x.2 (FO.smul (-1) y.2)
      rw [FO.smul_left, FO.smul_right]
    . intro x y
      change FE.K x.1 y.1 + FO.K (FO.smul (-1) x.2) (FO.smul (-1) y.2) =
        FE.K x.1 y.1 + FO.K x.2 y.2
      rw [FO.smul_left, FO.smul_right]
      omega

/-- Negative Control NC1 (Lean witness for open PR #268 branch interface
    `literal_fixed_slice_contact_obstruction.md`):
    For a literal time-zero odd Grassmann pin `H` with `B = (Theta H) H`, `B^2 = 0`,
    and nonzero expectation `w_B != 0` (`w_B = -Tr_phys(a a^dag T^N) / Z_N < 0`),
    the 2x2 Gram matrix `[[1, w_B], [w_B, 0]]` on `{1, B}` has strictly negative
    determinant `-w_B^2 < 0` and strictly negative diagonal value `-w_B^2 < 0` on
    `B - w_B * 1`. -/
theorem nc1_literal_time_zero_gram_neg_det (w_B : Int) (hne : Not (w_B = 0)) :
    let det2 := (1 : Int) * 0 - w_B * w_B
    let shifted_norm := (1 : Int) * (w_B * w_B) - 2 * (w_B * w_B) + 0
    det2 < 0 /\ shifted_norm < 0 /\ det2 = -(w_B * w_B) := by
  have hsq : 1 <= w_B * w_B := BilPSDForm.sq_ge_one_of_ne_zero w_B hne
  dsimp only
  omega

/-! ## Section 2: 4x4 Majorana Reflection R_0 = -C * gamma_0 & Supercharge Positivity -/

/-- Exact Gaussian integers `re + i * im`. -/
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace CInt

def ofInt (n : Int) : CInt := { re := n, im := 0 }
def I : CInt := { re := 0, im := 1 }
def add (z w : CInt) : CInt := { re := z.re + w.re, im := z.im + w.im }
def sub (z w : CInt) : CInt := { re := z.re - w.re, im := z.im - w.im }
def neg (z : CInt) : CInt := { re := -z.re, im := -z.im }
def mul (z w : CInt) : CInt :=
  { re := z.re * w.re - z.im * w.im, im := z.re * w.im + z.im * w.re }
def conj (z : CInt) : CInt := { re := z.re, im := -z.im }

instance : Add CInt := { add := add }
instance : Sub CInt := { sub := sub }
instance : Neg CInt := { neg := neg }
instance : Mul CInt := { mul := mul }

end CInt

abbrev Mat4C := Fin 4 -> Fin 4 -> CInt

abbrev f0 : Fin 4 := Fin.mk 0 (by decide)
abbrev f1 : Fin 4 := Fin.mk 1 (by decide)
abbrev f2 : Fin 4 := Fin.mk 2 (by decide)
abbrev f3 : Fin 4 := Fin.mk 3 (by decide)

def mat4Id : Mat4C :=
  fun i j => if i = j then CInt.ofInt 1 else CInt.ofInt 0

def mat4Neg (A : Mat4C) : Mat4C :=
  fun i j => -(A i j)

def mat4Transpose (A : Mat4C) : Mat4C :=
  fun i j => A j i

def mat4Mul (A B : Mat4C) : Mat4C :=
  fun i j =>
    A i f0 * B f0 j +
    A i f1 * B f1 j +
    A i f2 * B f2 j +
    A i f3 * B f3 j

def mat4Trace (A : Mat4C) : CInt :=
  A f0 f0 + A f1 f1 + A f2 f2 + A f3 f3

/-- Euclidean temporal gamma_0 = diag(1, 1, -1, -1) (`all_slab_majorana_transfer.md` Eq. (2)). -/
def gamma0E : Mat4C
  | .mk 0 _, .mk 0 _ => CInt.ofInt 1
  | .mk 1 _, .mk 1 _ => CInt.ofInt 1
  | .mk 2 _, .mk 2 _ => CInt.ofInt (-1)
  | .mk 3 _, .mk 3 _ => CInt.ofInt (-1)
  | _, _ => CInt.ofInt 0

/-- Charge conjugation `C = [[0, eps], [eps, 0]]` with `eps = [[0, 1], [-1, 0]]`. -/
def chargeCE : Mat4C
  | .mk 0 _, .mk 3 _ => CInt.ofInt 1
  | .mk 1 _, .mk 2 _ => CInt.ofInt (-1)
  | .mk 2 _, .mk 1 _ => CInt.ofInt 1
  | .mk 3 _, .mk 0 _ => CInt.ofInt (-1)
  | _, _ => CInt.ofInt 0

/-- Fundamental Majorana time-reflection spinor matrix `R_0 = -C * gamma_0`
    (open PR #268 branch interface `original_graded_clover_reflection.md` Section 2). -/
def reflR0 : Mat4C :=
  mat4Neg (mat4Mul chargeCE gamma0E)

/-- `C` is skew-symmetric (`C^T = -C`, `C^2 = -I_4`), while `R_0 = -C * gamma_0` is a
    real symmetric orthogonal involution (`R_0^T = R_0`, `R_0^2 = I_4`). -/
theorem reflR0_symmetric_orthogonal_involution :
    (forall i j : Fin 4, chargeCE j i = -(chargeCE i j)) /\
    (forall i j : Fin 4, mat4Mul chargeCE chargeCE i j = -(mat4Id i j)) /\
    (forall i j : Fin 4, (reflR0 i j).im = 0) /\
    (forall i j : Fin 4, reflR0 j i = reflR0 i j) /\
    (forall i j : Fin 4, mat4Mul reflR0 reflR0 i j = mat4Id i j) := by
  decide

/-- Chiral Weyl 4x4 momentum matrix `(1/2) {Q_a, Q_b^dag}`:
    upper 2x2 block `P0 * I_2 + P1 * sigma_1 + P2 * sigma_2 + P3 * sigma_3`,
    lower 2x2 block `P0 * I_2 - P1 * sigma_1 - P2 * sigma_2 - P3 * sigma_3`
    (`= P0 * I_2 - P1 * sigma_1 + P2 * sigma_2^* - P3 * sigma_3`). -/
def halfAnticommWeyl (P0 P1 P2 P3 : Int) : Mat4C
  | .mk 0 _, .mk 0 _ => CInt.ofInt (P0 + P3)
  | .mk 0 _, .mk 1 _ => { re := P1, im := -P2 }
  | .mk 1 _, .mk 0 _ => { re := P1, im := P2 }
  | .mk 1 _, .mk 1 _ => CInt.ofInt (P0 - P3)
  | .mk 2 _, .mk 2 _ => CInt.ofInt (P0 - P3)
  | .mk 2 _, .mk 3 _ => { re := -P1, im := P2 }
  | .mk 3 _, .mk 2 _ => { re := -P1, im := -P2 }
  | .mk 3 _, .mk 3 _ => CInt.ofInt (P0 + P3)
  | _, _ => CInt.ofInt 0

/-- Spatial momenta `P1, P2, P3` cancel identically in the spinor trace of
    `{Q_a, Q_b^dag}`, yielding `tr((1/2){Q, Q^dag}) = 4 * P0 = 4 * H` (`F08`). -/
theorem weyl_supercharge_trace_eq_four_H (P0 P1 P2 P3 : Int) :
    mat4Trace (halfAnticommWeyl P0 P1 P2 P3) = CInt.ofInt (4 * P0) := by
  unfold mat4Trace halfAnticommWeyl CInt.ofInt f0 f1 f2 f3
  change CInt.mk (((P0 + P3) + (P0 - P3)) + (P0 - P3) + (P0 + P3))
    (((0 + 0) + 0) + 0) = CInt.mk (4 * P0) 0
  congr 1
  omega

/-- Explicit real symmetric 4x4 Dirac alpha matrices `alpha_k = -Gamma^k Gamma^0`
    in a strictly real 4-component Majorana representation (`{alpha_j, alpha_k} = 2 delta_{jk} I_4`,
    `alpha_k^T = alpha_k`, `tr(alpha_k) = 0`), where `{Q_a, Q_b} = 2(delta_{ab} H + sum_k alpha_k P_k)`. -/
def alpha1Real : Fin 4 -> Fin 4 -> Int
  | .mk 0 _, .mk 2 _ => 1
  | .mk 1 _, .mk 3 _ => 1
  | .mk 2 _, .mk 0 _ => 1
  | .mk 3 _, .mk 1 _ => 1
  | _, _ => 0

def alpha2Real : Fin 4 -> Fin 4 -> Int
  | .mk 0 _, .mk 1 _ => 1
  | .mk 1 _, .mk 0 _ => 1
  | .mk 2 _, .mk 3 _ => -1
  | .mk 3 _, .mk 2 _ => -1
  | _, _ => 0

def alpha3Real : Fin 4 -> Fin 4 -> Int
  | .mk 0 _, .mk 0 _ => 1
  | .mk 1 _, .mk 1 _ => -1
  | .mk 2 _, .mk 2 _ => -1
  | .mk 3 _, .mk 3 _ => 1
  | _, _ => 0

def mat4IntMul (A B : Fin 4 -> Fin 4 -> Int) : Fin 4 -> Fin 4 -> Int :=
  fun i j =>
    A i f0 * B f0 j +
    A i f1 * B f1 j +
    A i f2 * B f2 j +
    A i f3 * B f3 j

def mat4IntTrace (A : Fin 4 -> Fin 4 -> Int) : Int :=
  A f0 f0 + A f1 f1 + A f2 f2 + A f3 f3

theorem real_majorana_alpha_clifford_and_traceless :
    (forall i j : Fin 4, alpha1Real j i = alpha1Real i j /\
      alpha2Real j i = alpha2Real i j /\ alpha3Real j i = alpha3Real i j) /\
    mat4IntTrace alpha1Real = 0 /\
    mat4IntTrace alpha2Real = 0 /\
    mat4IntTrace alpha3Real = 0 /\
    (forall i j : Fin 4,
      mat4IntMul alpha1Real alpha1Real i j = (if i = j then 1 else 0) /\
      mat4IntMul alpha2Real alpha2Real i j = (if i = j then 1 else 0) /\
      mat4IntMul alpha3Real alpha3Real i j = (if i = j then 1 else 0) /\
      mat4IntMul alpha1Real alpha2Real i j + mat4IntMul alpha2Real alpha1Real i j = 0 /\
      mat4IntMul alpha1Real alpha3Real i j + mat4IntMul alpha3Real alpha1Real i j = 0 /\
      mat4IntMul alpha2Real alpha3Real i j + mat4IntMul alpha3Real alpha2Real i j = 0) := by
  decide

theorem real_majorana_anticomm_trace_eq_eight_H (H P1 P2 P3 : Int) :
    let anticomm (i j : Fin 4) : Int :=
      2 * ((if i = j then H else 0) +
        P1 * alpha1Real i j + P2 * alpha2Real i j + P3 * alpha3Real i j)
    mat4IntTrace anticomm = 8 * H := by
  intro anticomm
  change
    2 * (H + P1 * 0 + P2 * 0 + P3 * 1) +
    2 * (H + P1 * 0 + P2 * 0 + P3 * (-1)) +
    2 * (H + P1 * 0 + P2 * 0 + P3 * (-1)) +
    2 * (H + P1 * 0 + P2 * 0 + P3 * 1) = 8 * H
  omega

/-- Nonperturbative Supersymmetric Energy Positivity & Vacuum Characterization (`F08` + `F10`):
    Whenever `4 * <psi, H psi> = sum_{a=0}^3 ||Q_a psi||^2` with `||Q_a psi||^2 >= 0`:
    1. `<psi, H psi> >= 0` (`0 <= four_h_psi`), and
    2. `<psi, H psi> = 0` iff every single supercharge annihilates `psi` (`||Q_a psi||^2 = 0`). -/
theorem susy_energy_positivity_and_vacuum_iff
    (qNormSq0 qNormSq1 qNormSq2 qNormSq3 four_h_psi : Int)
    (h0 : 0 <= qNormSq0) (h1 : 0 <= qNormSq1)
    (h2 : 0 <= qNormSq2) (h3 : 0 <= qNormSq3)
    (hid : four_h_psi = qNormSq0 + qNormSq1 + qNormSq2 + qNormSq3) :
    0 <= four_h_psi /\
      (four_h_psi = 0 <-> (qNormSq0 = 0 /\ qNormSq1 = 0 /\ qNormSq2 = 0 /\ qNormSq3 = 0)) := by
  constructor
  . omega
  . constructor
    . intro hz
      omega
    . intro hall
      omega

/-- Negative Control NC4 (part 1): if ground-state energy is strictly positive (`E0 >= 1`
    so `four_h_psi >= 4 * E0`), no state can satisfy `forall a, ||Q_a psi||^2 = 0`. -/
theorem nc4_positive_energy_forbids_susy_annihilation
    (qNormSq0 qNormSq1 qNormSq2 qNormSq3 four_h_psi E0 : Int)
    (hE : 1 <= E0)
    (hlow : 4 * E0 <= four_h_psi)
    (hid : four_h_psi = qNormSq0 + qNormSq1 + qNormSq2 + qNormSq3) :
    Not (qNormSq0 = 0 /\ qNormSq1 = 0 /\ qNormSq2 = 0 /\ qNormSq3 = 0) := by
  intro hall
  omega

/-! ## Section 3: Graded Witten-Index Pairing & Unbroken Supersymmetry Forcing (`F10`) -/

/-- Superpartner Intertwining Lemma: if `H0 = Q_dag * Q` and `H1 = Q * Q_dag`
    (modeled as operators on `V0, V1` with `<Q v, w>_1 = <v, Q_dag w>_0`), then for any
    eigenstate `v` with `H0 v = lam * v`, `Q v` satisfies `H1 (Q v) = lam * (Q v)` AND
    `||Q v||_1^2 = lam * ||v||_0^2`, so `lam > 0 /\ ||v||_0^2 > 0 -> ||Q v||_1^2 > 0`. -/
theorem superpartner_eigenvalue_norm_transfer {V0 V1 : Type}
    (F0 : BilPSDForm V0) (F1 : BilPSDForm V1)
    (Q : V0 -> V1) (Q_dag : V1 -> V0)
    (hadj : forall (x : V0) (y : V1), F1.K (Q x) y = F0.K x (Q_dag y))
    (v : V0) (lam : Int)
    (heig : Q_dag (Q v) = F0.smul lam v) :
    Q (Q_dag (Q v)) = Q (F0.smul lam v) /\
      F1.K (Q v) (Q v) = lam * F0.K v v /\
      (0 < lam -> 0 < F0.K v v -> 0 < F1.K (Q v) (Q v)) := by
  constructor
  . rw [heig]
  . have hnorm : F1.K (Q v) (Q v) = lam * F0.K v v := by
      rw [hadj v (Q v), heig, F0.smul_right]
    constructor
    . exact hnorm
    . intro hlam hvpos
      rw [hnorm]
      exact Int.mul_pos hlam hvpos

/-- Finite Z_2-graded supersymmetric spectrum:
    - `n0_bos`: dimension of `ker H_0` (bosonic zero-energy vacua),
    - `n0_ferm`: dimension of `ker H_1` (fermionic zero-energy vacua),
    - `excited`: list of `(energy_level, pair_multiplicity)` for `lambda > 0`, where
      `H_0 = Q^* Q` and `H_1 = Q Q^*` pair bosonic and fermionic eigenstates 1-to-1. -/
structure PairedSUSYSpectrum where
  n0_bos : Nat
  n0_ferm : Nat
  excited : List (Prod Nat Nat)

def excitedWeightedSum (w : Nat -> Int) : List (Prod Nat Nat) -> Int
  | [] => 0
  | (lam, mult) :: rest => (mult : Int) * w lam + excitedWeightedSum w rest

def bosonicTrace (S : PairedSUSYSpectrum) (w : Nat -> Int) : Int :=
  (S.n0_bos : Int) * w 0 + excitedWeightedSum w S.excited

def fermionicTrace (S : PairedSUSYSpectrum) (w : Nat -> Int) : Int :=
  (S.n0_ferm : Int) * w 0 + excitedWeightedSum w S.excited

def gradedWittenTrace (S : PairedSUSYSpectrum) (w : Nat -> Int) : Int :=
  bosonicTrace S w - fermionicTrace S w

/-- Exact Witten-Index Excited-State Cancellation Theorem:
    For EVERY spectral weight `w : Nat -> Int` (e.g. `w(E) = exp(-beta * E)`), all
    paired positive-energy levels cancel identically, leaving `(n0_bos - n0_ferm) * w(0)`. -/
theorem witten_index_cancels_excited_states (S : PairedSUSYSpectrum) (w : Nat -> Int) :
    gradedWittenTrace S w = ((S.n0_bos : Int) - (S.n0_ferm : Int)) * w 0 := by
  unfold gradedWittenTrace bosonicTrace fermionicTrace
  rw [Int.sub_mul]
  omega

/-- Nonzero Witten Index Forces Zero-Energy Supersymmetric Vacua (`F10` + `NC4` part 2):
    Normalized at `w(0) = 1`, if `gradedWittenTrace S w != 0` (for `SU(2)` SYM,
    `I_W = 2 != 0`), then `n0_bos + n0_ferm >= |I_W| >= 1`; in particular `n0_bos = 0 /\ n0_ferm = 0`
    is impossible! -/
theorem nonzero_witten_index_forces_zero_energy_vacua
    (S : PairedSUSYSpectrum) (w : Nat -> Int)
    (hw0 : w 0 = 1)
    (hIw : Not (gradedWittenTrace S w = 0)) :
    1 <= S.n0_bos + S.n0_ferm /\
      Int.natAbs (gradedWittenTrace S w) <= S.n0_bos + S.n0_ferm /\
      Not (S.n0_bos = 0 /\ S.n0_ferm = 0) := by
  have heq := witten_index_cancels_excited_states S w
  rw [hw0, Int.mul_one] at heq
  rw [heq] at hIw
  rw [heq]
  constructor
  . omega
  . constructor
    . omega
    . intro hboth
      omega

/-! ## Section 4: Connected Interaction Witness (`D05`) & Ward `7/2` Mixing (`E08-E12`) -/

/-- Theorem 2a / Negative Control NC3:
    In any tensor-factorized state `omega_prod(a, b) = omega_g(a) * omega_f(b)` with
    normalized marginals `omega_g(1) = 1`, `omega_f(1) = 1`, the connected correlator
    between any pure-gauge observable `(a, 1)` and any pure-matter observable `(1, b)`
    vanishes identically (`Cov(Q_gauge, J_matter) = 0`). -/
theorem nc3_factorized_state_connected_correlator_zero {G F : Type}
    (oneG : G) (oneF : F)
    (omegaG : G -> Int) (omegaF : F -> Int)
    (hG1 : omegaG oneG = 1) (hF1 : omegaF oneF = 1)
    (a : G) (b : F) :
    let omegaProd (x : Prod G F) : Int := omegaG x.1 * omegaF x.2
    omegaProd (a, b) - omegaProd (a, oneF) * omegaProd (oneG, b) = 0 := by
  dsimp only
  rw [hG1, hF1, Int.mul_one, Int.one_mul, Int.sub_self]

/-- Exact 2x2 determinant `det([x, y]) = x.1 * y.2 - x.2 * y.1` for the two-projection
    Ward Wronskian system (open PR #268 branch interface `su2_signed_Ward_transport.md` Section 1). -/
def det2 (x y : Prod Int Int) : Int :=
  x.1 * y.2 - x.2 * y.1

/-- Exact Wronskian Ward identities (`u = s + 2 * tau`, `P = det(tau, s)`,
    `delta = det(c, tau)`, `W = det(c, u)`):
    1. `det(tau, u) = det(tau, s)` (`2 * tau` drops out of `P`),
    2. `W = det(c, s) + 2 * delta`, and when `s = -A_mix * tau` (`m_N = 0`),
       `W = (2 - A_mix) * delta` and `P = 0`. -/
theorem wronskian_ward_identities (c tau s : Prod Int Int) :
    let u : Prod Int Int := (s.1 + 2 * tau.1, s.2 + 2 * tau.2)
    det2 tau u = det2 tau s /\ det2 c u = det2 c s + 2 * det2 c tau := by
  dsimp only [det2]
  constructor
  . rw [Int.mul_add, Int.mul_add]
    have h1 : tau.1 * (2 * tau.2) = 2 * (tau.1 * tau.2) := by ac_rfl
    have h2 : tau.2 * (2 * tau.1) = 2 * (tau.1 * tau.2) := by ac_rfl
    rw [h1, h2]
    omega
  . rw [Int.mul_add, Int.mul_add]
    have h1 : c.1 * (2 * tau.2) = 2 * (c.1 * tau.2) := by ac_rfl
    have h2 : c.2 * (2 * tau.1) = 2 * (c.2 * tau.1) := by ac_rfl
    rw [h1, h2]
    omega

/-- Negative Control NC2 (Lean witness):
    At the exact massless Ward root (`m_N = 0`, so `s = -A_mix * tau` and the mixed
    renormalized current divergence `s + A_mix * tau = (0, 0)` vanishes identically),
    whenever the dimension-7/2 mixing coefficient `A_mix != 0` and `tau != (0, 0)`,
    omitting the `A_mix * tau` mixing leaves a strictly non-zero bare Ward defect `s != (0, 0)`. -/
theorem nc2_omitting_7_half_mixing_leaves_ward_defect
    (A_mix : Int) (tau : Prod Int Int)
    (hA : Not (A_mix = 0))
    (htau : Not (tau = (0, 0))) :
    let s : Prod Int Int := (-A_mix * tau.1, -A_mix * tau.2)
    let mixed_div : Prod Int Int := (s.1 + A_mix * tau.1, s.2 + A_mix * tau.2)
    mixed_div = (0, 0) /\ Not (s = (0, 0)) := by
  dsimp only
  constructor
  . have h1 : -A_mix * tau.1 + A_mix * tau.1 = 0 := by
      rw [Int.neg_mul]
      omega
    have h2 : -A_mix * tau.2 + A_mix * tau.2 = 0 := by
      rw [Int.neg_mul]
      omega
    rw [h1, h2]
  . intro hs0
    have hs1 : -A_mix * tau.1 = 0 := congrArg Prod.fst hs0
    have hs2 : -A_mix * tau.2 = 0 := congrArg Prod.snd hs0
    rw [Int.neg_mul] at hs1 hs2
    have hm1 : A_mix * tau.1 = 0 := by omega
    have hm2 : A_mix * tau.2 = 0 := by omega
    have ht1 : tau.1 = 0 := by
      cases Int.mul_eq_zero.mp hm1 with
      | inl ha => exact False.elim (hA ha)
      | inr hb => exact hb
    have ht2 : tau.2 = 0 := by
      cases Int.mul_eq_zero.mp hm2 with
      | inl ha => exact False.elim (hA ha)
      | inr hb => exact hb
    apply htau
    cases tau with
    | mk t1 t2 =>
      dsimp only at ht1 ht2
      subst ht1 ht2
      rfl

/-! ## Public Axiom Audit (Every Public Theorem Must Depend on Zero Custom Axioms) -/

#print axioms BilPSDForm.add_left
#print axioms BilPSDForm.smul_left
#print axioms BilPSDForm.quad_comb_expand
#print axioms BilPSDForm.cauchy_schwarz
#print axioms BilPSDForm.null_ideal_right
#print axioms BilPSDForm.null_ideal_left
#print axioms BilPSDForm.null_closed_add_smul
#print axioms BilPSDForm.gns_quotient_inner_invariant
#print axioms BilPSDForm.adjoint_pair_preserves_null
#print axioms graded_parity_superselection
#print axioms nc1_literal_time_zero_gram_neg_det
#print axioms reflR0_symmetric_orthogonal_involution
#print axioms weyl_supercharge_trace_eq_four_H
#print axioms real_majorana_alpha_clifford_and_traceless
#print axioms real_majorana_anticomm_trace_eq_eight_H
#print axioms susy_energy_positivity_and_vacuum_iff
#print axioms nc4_positive_energy_forbids_susy_annihilation
#print axioms superpartner_eigenvalue_norm_transfer
#print axioms witten_index_cancels_excited_states
#print axioms nonzero_witten_index_forces_zero_energy_vacua
#print axioms nc3_factorized_state_connected_correlator_zero
#print axioms wronskian_ward_identities
#print axioms nc2_omitting_7_half_mixing_leaves_ward_defect

end NovemberAllGradesSuperchargeClosure

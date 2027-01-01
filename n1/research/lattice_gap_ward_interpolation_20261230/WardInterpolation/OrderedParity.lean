import LatticeDag.SameLimit
import PairedWords.OrderParity
import WardInterpolation.Ordered

/-! The finite ordered AP word is invariant under simultaneous fermion
parity. This step retains the internal contact operator and its ordered
mean. Only the parity component of OneMap.Covariant is used. -/

noncomputable section
open LatticeGap GoT LatticeGap.Xi
open LatticeDag LatticeDag.Symmetry LatticeDag.Ordered LatticeDag.OneMap
open XuGap.ActualFiniteSU2OverlapU01

namespace WardInterpolation.Native

section Finite
variable {n : ℕ} [NeZero n]

theorem parity_value {p : ZMod 2} {x : Obs n} (hx : x ∈ Exchange.Par n p) :
    obsPar n x = (-1 : ℂ) ^ p.val • x := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add, hi, hj, smul_add]
  | smul c _ _ hi => rw [map_smul, hi, smul_comm]
  | mem x hx =>
    obtain ⟨l, rfl, rfl⟩ := hx
    rw [obsPar_mon, neg_one_pow_val]

/-- Ordering commutes with the sign automorphism on arbitrary free
polynomials, including sums of mixed parity. -/
theorem order_par (x : Obs n) : order (obsPar n x) = obsPar n (order x) := by
  induction Exchange.mem_mon x using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => rw [map_add, map_add, map_add, map_add, hi, hj]
  | smul _ _ _ hi => rw [map_smul, map_smul, map_smul, map_smul, hi]
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [obsPar_mon, map_smul, PairedWords.order_mon,
      parity_value (PairedWords.orderWord_parity l), neg_one_pow_val]

end Finite

/-- Simultaneously twist all labels, preserving their order and tests. -/
def twist (l : Word Label) : Word Label := l.map fun p => (lpar p.1, p.2)

theorem twist_tests (l : Word Label) : tests (twist l) = tests l := by
  induction l with
  | nil => rfl
  | cons p l ih => exact congrArg (List.cons p.2) ih

section Lattice
variable {tr : Trajectory} {R : Renormalization tr}
    (cov : ∀ V, fam R (lpar V) = fpar (fam R V))

include cov

theorem fieldAO_par (i N : ℕ) (V : Label) (f : Test) (U : Config (tr.size i N)) :
    fieldAO R i N (lpar V) f U = obsPar _ (fieldAO R i N V f U) := by
  have h (W : Config (tr.size i N)) :
      order (R.smear i N (lpar V) f W) = obsPar _ (order (R.smear i N V f W)) := by
    change order (OneMap.smear tr i N (fam R (lpar V)) f W) = _
    rw [cov, OneMap.smear_par, order_par]
    rfl
  have e : meanO R i N (lpar V) f = meanO R i N V f := by
    unfold meanO
    simp_rw [h]
    exact expect_obsPar _ _ (fun W => order (R.smear i N V f W))
  simp only [fieldAO, e, h, map_sub, AlgHom.commutes]

theorem corrAO_par (i N : ℕ) (l : Word Label) :
    corrAO R i N (twist l) = corrAO R i N l := by
  unfold corrAO
  rw [← expect_obsPar _ _ (fun U => (l.map fun p => fieldAO R i N p.1 p.2 U).prod)]
  congr 1
  funext U
  simp only [map_list_prod, twist, List.map_map, Function.comp_def, fieldAO_par cov]

end Lattice

variable {P : Programme}

def flipped (p : Probe P) : Probe P :=
  ⟨p.s, p.g, p.F, twist p.l, by rw [twist_tests]; exact p.ok⟩

section Current
variable {R' : Renormalization P.tr} (cov : ∀ V, fam R' (lpar V) = fpar (fam R' V))

include cov

theorem insert_par (p : Probe P) (y : Label) :
    (observations R').insert p (lpar y) = (observations R').insert (flipped p) y := by
  funext d
  have e := corrAO_par cov (p.s.p d.1) (p.s.c d.2) ((lpar y, p.g) :: p.l)
  change corrAO R' _ _ ((lpar (lpar y), p.g) :: twist p.l) = _ at e
  rw [lpar_lpar] at e
  exact e.symm

variable {J : Fin 4 → Label} (odd : ∀ μ, lpar (J μ) = -J μ)
include odd

/-- An odd current beside an even label. The spectator may have mixed
parity. No cyclic exchange is made. -/
theorem shell_par (s : Selection P.R) (g F : Test) (l : Word Label)
    {V : Label} (hv : lpar V = V) :
    shell R' s J g F (twist l) V = -shell R' s J g F l V := by
  funext d
  change flux R' s J V g F (twist l) d.1 d.2 = -flux R' s J V g F l d.1 d.2
  rw [flux, flux, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  let i := s.p d.1
  let N := s.c d.2
  let f := partialT μ F
  have e := corrAO_par cov i N ((J μ, f) :: (V, g) :: l)
  change corrAO R' i N ((lpar (J μ), f) :: (lpar V, g) :: twist l) = _ at e
  rw [odd, hv] at e
  have neg := (slot R' i N [] f ((V, g) :: twist l)).map_neg (J μ)
  have he : -corrAO R' i N ((J μ, f) :: (V, g) :: twist l) =
      corrAO R' i N ((J μ, f) :: (V, g) :: l) := neg.symm.trans e
  simpa only [neg_neg] using congrArg Neg.neg he

/-- The scalar disappears identically for these inputs at *every*
finite period and cutoff. There is no zero-energy hypothesis. -/
theorem anchor_zero (p : Probe P) {V : Label} (hv : lpar V = V) :
    (current R' J).anchor p V = 0 := by
  have e : (current R' J).anchor p V = -(current R' J).anchor p V :=
    shell_par cov odd p.s p.g (reference p.g) [] hv
  have h : (2 : ℂ) • (current R' J).anchor p V = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem corrected_odd (p : Probe P) {V : Label} (hv : lpar V = V) :
    correct (observations R') (current R' J) V (flipped p) =
      -correct (observations R') (current R' J) V p := by
  have e : (current R' J).flux (flipped p) V = -(current R' J).flux p V :=
    shell_par cov odd p.s p.g p.F p.l hv
  have clean (u : Probe P) :
      correct (observations R') (current R' J) V u =
        ((0 : Value), readArray ((current R' J).flux u V)) := by
    let a := readArray ((current R' J).anchor u V)
    change (a - constants (scalar a),
      readArray ((current R' J).flux u V) - scalar a • readArray ((observations R').word u)) = _
    have ha : a = 0 := by unfold a; rw [anchor_zero cov odd u hv, map_zero]
    simp only [ha, map_zero, zero_smul, sub_zero]
  rw [clean, clean p, e, map_neg]
  exact Prod.ext (neg_zero.symm) rfl

end Current
end WardInterpolation.Native
end

import ChargeLimit.AxialRows
import ChargeLimit.DisjointWords

/-! Pass the exact auxiliary symmetry to the original separated
observable, before integration over the links. -/
noncomputable section
open Paper
namespace ChargeLimit.Finite

variable {N : ℕ+} {k : ℕ} {U : GaugeField (N*2)} {B : FieldOp N}

structure AuxiliaryLaw (U : GaugeField (N*2)) (B : FieldOp N) where
  J : Double N →ₗ[ℂ] ℂ
  F : Grassmann N →ₐ[ℂ] Grassmann N
  c : ℂ
  ne : c ≠ 0
  six : Six
  parts : Parts J
  physical_mean : ∀ X, J (physical N X) = c * berezin (gaussian B * X)
  acts : Acts U F
  invariant : ∀ X, J (shiftedField N (F X)) = J (shiftedField N X)

variable (h : AuxiliaryLaw U B)
include h

theorem AuxiliaryLaw.change (Z : MatrixZ) (w : Sites N) (hw : (w.map Prod.fst).Nodup) :
    h.J (shiftedField N (rawWord Z U w)) = h.c * berezin (gaussian B * literal Z U w) :=
  (h.parts.word h.six Z U w hw).trans (h.physical_mean _)

theorem AuxiliaryLaw.rotate (Z : MatrixZ) (l : Fin k → Paper.Field) {x : Fin k → Lattice N}
    (hx : Function.Injective x) : berezin (gaussian B * letters (rotate Z) l x U) =
      berezin (gaussian B * letters Z l x U) := by
  have e := h.invariant (rawWord Z U (sites l x))
  rw [h.acts.word,h.change _ _ (sites_nodup hx l),h.change _ _ (sites_nodup hx l),
    sites_literal,sites_literal] at e
  exact mul_left_cancel₀ h.ne e

omit h in
lemma eigen_word {Z : MatrixZ} {l : Fin k → Paper.Field} (he : ∀ i, EigenRow Z (l i))
    (x : Fin k → Lattice N) (U : GaugeField (N*2)) :
    rawWord (rotate Z) U (sites l x) = (∏ j, phase (l j)) • rawWord Z U (sites l x) := by
  simp only [rawWord,sites,List.map_ofFn]
  exact scalar_prod fun j => raw_eigen (he j) (x j) U

theorem AuxiliaryLaw.vanishes {Z : MatrixZ} {l : Fin k → Paper.Field} (he : ∀ i, EigenRow Z (l i))
    (hn : (∏ j, phase (l j)) ≠ 1) {x : Fin k → Lattice N} (hx : Function.Injective x) :
    berezin (gaussian B * letters Z l x U) = 0 := by
  have e := h.invariant (rawWord Z U (sites l x))
  rw [h.acts.word,eigen_word he,map_smul (shiftedField N),map_smul,smul_eq_mul,
    h.change _ _ (sites_nodup hx l),sites_literal] at e
  apply mul_left_cancel₀ h.ne
  rw [mul_zero]
  exact (mul_eq_zero.mp ((sub_mul _ _ _).trans
    (by rw [one_mul,e,sub_self]))).resolve_left (sub_ne_zero.mpr hn)

end ChargeLimit.Finite

import SectorGap.JetLabels

/-!
# Changing the representatives in a whole renormalization

The change costs no additional loss in the original estimate. It
preserves each coefficient as a classical polynomial. The finite
correlation comparison below starts with the changed representatives.
-/

noncomputable section
open GoT LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit Filter
open LatticeDag.Symmetry
open SectorGap.LocalOrder.Quartic (exponent)
open SectorGap.LocalOrder.Wick (roster expand_raw)
namespace SectorGap.LocalOrder.Jets.Reduction

variable (A : Reduction) {tr : Trajectory} (R : Renormalization tr)

theorem bound (n : ℕ) (V : Label) (hv : V ∈ Label.dim n)
    (γ : List (Fin 4)) (l : List Factor) (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, ∀ i N, ‖coeffL l (A.op (R.ren i N V γ))‖ ≤
      D * tr.a N ^ exponent ε n γ l := by
  choose C h using fun u => R.ren_bound n V hv γ u ε he
  refine ⟨∑ u ∈ roster (n - 2*γ.length), C u * ‖coeffL l (A.op (word u))‖,fun i N => ?_⟩
  have e := expand_raw (P := R.ren i N V γ) (k := n - 2*γ.length) (R.ren_dim i N n V hv γ).1
  rw [e,map_sum,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [map_smul,map_smul,smul_eq_mul,norm_mul]
  by_cases d : wordWeight l = wordWeight u
  · refine (mul_le_mul_of_nonneg_right (h u i N) (norm_nonneg _)).trans ?_
    unfold exponent
    rw [d,mul_right_comm]
  simp only [slice_coeff (A.exactWeight u) d,norm_zero,mul_zero,zero_mul,le_refl]

def renormalize : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap A.op).comp (R.ren i N)
  ren_dim i N n V h γ := (A.polynomial (R.ren_dim i N n V h γ)).1
  ren_bound n V h γ l ε he := A.bound R n V h γ l ε he

theorem row (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (A.renormalize R).ren i N V γ = A.op (R.ren i N V γ) := rfl

theorem representative (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    classicalZero.mkQ ((A.renormalize R).ren i N V γ) =
    classicalZero.mkQ (R.ren i N V γ) := A.same _

theorem all_rows (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (A.renormalize R).ren i N V γ ∈ Wick.groupedSpace := by
  obtain ⟨k,b⟩ := OneMap.exists_dim V
  exact (A.polynomial (R.ren_dim i N k V b γ)).2

theorem support (G : Set Label) : Wick.Support (A.renormalize R) G :=
  fun i V _ => Eventually.of_forall fun N γ => A.all_rows R i N V γ

theorem equality (i : ℕ) (F : Finset Label) : ∀ᶠ N in atTop, ∀ w : Word,
    (∀ p ∈ w, p.1 ∈ F) → LatticeGap.Xi.corrA (A.renormalize R) i N w =
      corrAO (Wick.transform (A.renormalize R)) i N w :=
  Wick.exact_words _ Set.univ (A.support R _) i F (fun _ _ => trivial)

theorem contact (G : Set Label) :
    ContactIsLower G (A.renormalize R) (scalar (A.renormalize R))
      (Wick.transform (A.renormalize R)) (meanO (Wick.transform (A.renormalize R))) :=
  Wick.bridge _ G (A.support R G)

end SectorGap.LocalOrder.Jets.Reduction

#print axioms SectorGap.LocalOrder.Jets.Reduction.bound
#print axioms SectorGap.LocalOrder.Jets.Reduction.representative
#print axioms SectorGap.LocalOrder.Jets.Reduction.all_rows
#print axioms SectorGap.LocalOrder.Jets.Reduction.support
#print axioms SectorGap.LocalOrder.Jets.Reduction.equality
#print axioms SectorGap.LocalOrder.Jets.Reduction.contact

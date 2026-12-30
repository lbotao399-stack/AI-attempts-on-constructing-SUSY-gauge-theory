import Physical

/-! Common interface for the source-declaration client and the full imports.
The callback is the raw, undivided, field-order coefficient on ordered slots. -/
set_option autoImplicit false
noncomputable section
open Actual1655 Majorana1655 Finset
open scoped Matrix
namespace Contact1655

def layout (v : ℕ) : Frame (Slots v) where
  slots := chargeSlots slotAt (List.finRange v)
  inc := slotAt_increasing v
  full := slotAt_full v
  count := by
    have nd := (slotAt_increasing v).imp (fun h => ne_of_lt h)
    rw [← List.toFinset_card_of_nodup nd,slotAt_full,Finset.card_univ]

variable {I : Type} [Fintype I] [LinearOrder I]

/-- One source polynomial, both methods of computing its linear
coefficient, and the balanced and odd specializations. -/
structure Reading (J : (ℂ → ℂ) → ℂ → Prop) (e : Frame I) (A C : Mat I)
    (es os : Rows I) (Z : ℂ → ℂ) : Prop where
  allMass : ∀ m, Z m = grouped es os (ordinary (affine A C m))
  polynomial : J Z (dSource e A C es os)
  cancellation : dExpanded e A C es os = pair es.reverse os (dOrd e A C)
  balance : es.length = os.length →
    (∀ m, Z m = minor es os * exponential (affine A C m) univ) ∧
    dSource e A C es os = minor es os * dOrd e A C []
  odd : es.length = os.length → ∀ d : ℕ, Fintype.card I = 2*d → exponential A univ = 0 →
    Z 0 = 0 ∧ J Z (minor es os * saturation (numerator false A C d [] e.slots) (unitAt 1))

variable {J : (ℂ → ℂ) → ℂ → Prop}

theorem compile (L : Calculus J) (e : Frame I) (A C : Mat I) (a : Aᵀ = -A) (c : Cᵀ = -C)
    (es os : Rows I) : Reading J e A C es os (fun m => source (affine A C m) es os) where
  allMass m := identity16 _ (affine_skew A C a c m) es os
  polynomial := jet_source L e A C a c es os
  cancellation := differentiated16 L e A C a c es os
  balance h := ⟨fun m => balanced _ (affine_skew A C a c m) _ _ h,
    jet_balanced L e A C a c es os h⟩
  odd h d size zero := by
    obtain ⟨z,dz⟩ := odd_balanced L e A C a c es os h d size zero
    rw [at0,← dz]
    exact ⟨z,jet_source L e A C a c es os⟩

theorem callback (L : Calculus J) (e : Frame I) (C D : Mat I)
    (inv : (-C)*C = 1) (a : (C*D)ᵀ = -(C*D)) (c : Cᵀ = -C)
    (read : ℂ → Rows I → ℂ)
    (ok : ∀ m rs, read m rs = ordinary (affine (C*D) C m) rs)
    (u v : ℂ) (V W : Rows I) :
    Reading J e (C*D) C (dualRows (-C) u V) (ordinaryRows v W)
      (fun m => physical D (-C) u v m V W (read m)) := by
  have k : (-C)ᵀ = -(-C) := by rw [Matrix.transpose_neg,c]
  have eq (m : ℂ) : physical D (-C) u v m V W (read m) =
      source (affine (C*D) C m) (dualRows (-C) u V) (ordinaryRows v W) := by
    rw [physical_eq C _ _ inv k a c,as_prescribed _ _ _ _ (ok m)]
  simp only [eq]
  exact compile L e _ _ a c _ _

/-- Balanced coefficient with exactly the two reciprocal dilations removed. -/
theorem scaled_balance {e : Frame I} {A C K : Mat I} {u v : ℂ} {V W : Rows I} {Z : ℂ → ℂ}
    (read : Reading J e A C (dualRows K u V) (ordinaryRows v W) Z)
    (uv : u*v = 1) (h : V.length = W.length) :
    J Z (minor (dualRows K 1 V) W * dOrd e A C []) := by
  have len : (dualRows K u V).length = (ordinaryRows v W).length := by
    simp [dualRows,ordinaryRows,h]
  have p := read.polynomial
  rwa [(read.balance len).2,minor_physical K u v uv] at p

/-- The derivative at any chosen mass uses the same contact program.
The shifted pencil has endpoint difference C-A, not C minus its new base. -/
theorem anywhere (L : Calculus J) (e : Frame I) (A C : Mat I) (a : Aᵀ = -A)
    (c : Cᵀ = -C) (z : ℂ) (es os : Rows I) :
    J (fun m => source (affine A C (z+m)) es os)
      (dSource e (affine A C z) (affine A C z + (C-A)) es os) := by
  simp only [recenter A C z]
  exact jet_source L e _ _ (affine_skew A C a c z) (recenter_skew A C a c z) es os

end Contact1655

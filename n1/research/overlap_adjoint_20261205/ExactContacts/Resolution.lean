import ExactContacts.Inverse
import ExactContacts.Axis
import SectorGap.BlockBridge

/-!
# Fieldwise decomposition, without a determinant hypothesis

The remainder uses the difference of the full bilinear kernels. The
Wick polynomial in the difference includes all multiple contractions.
Here the vanishing criterion is the original common block condition.
-/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 SectorGap.LocalOrder
open LatticeDag.Ordered
open SectorGap.LocalOrder.Wick (scaleBy correct constant clean site)
namespace ExactContacts

variable {n : ℕ} [NeZero n]

def remainder (U : Config n) (x : Site n) : Raw →ₗ[ℂ] Raw :=
  (wick fermion (pairAt U x - Wick.pairing) - 1) ∘ₗ wick fermion Wick.pairing

theorem remainder_apply (U : Config n) (x : Site n) (P : Raw) :
    remainder U x P = wick fermion (pairAt U x) P - wick fermion Wick.pairing P := by
  change wick fermion (pairAt U x - Wick.pairing) (wick fermion Wick.pairing P) -
    wick fermion Wick.pairing P = _
  have h : Supported fermion (pairAt U x - Wick.pairing) :=
    (site_supported U x).add pairing_supported.neg
  rw [wick_add h pairing_supported,sub_add_cancel]

theorem site_plain {a : ℝ} (ha : 0 < a) (U : Config n) (x : Site n) (P : Raw) :
    polyAt a U x (plainAt a P) =
      site U x (wick fermion Wick.pairing (scaleBy a (-1) P)) -
        unitAt a P • (1 : Obs n) := by
  rw [Wick.poly_units,plain_apply,Wick.scaleBy_inv ha,Wick.clean_apply,map_sub,map_smul,
    map_one,unit_apply]

theorem site_formula {a : ℝ} (ha : 0 < a) (U : Config n) (x : Site n) (P : Raw) :
    order (polyAt a U x P) =
      polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) +
        site U x (remainder U x (scaleBy a (-1) P)) := by
  rw [site_plain ha,sub_add_cancel,remainder_apply,map_sub,add_sub_cancel,Wick.poly_units]
  exact original_site ..

theorem matching (U : Config n) (x : Site n) {p q : Factor}
    (h : Wick.Compatible n p.1 q.1) : pairAt U x p q = Wick.pairing p q := by
  rcases p with ⟨(⟨ds,μ,ν⟩|⟨ds,α⟩),i⟩ <;> rcases q with ⟨(⟨es,ρ,σ⟩|⟨es,β⟩),j⟩ <;>
    try simp [pairAt,Wick.pairing,Wick.metric]
  change Blocks.Common ds es ∧ ds.length + es.length < n at h
  have t := Blocks.contact_kernel U h.1 h.2 (x,α,i) (x,β,j) rfl
  by_cases c : i = j <;> simpa [kernel,contact,charge,liftSpin,c] using t

theorem matching_zero (U : Config n) (x : Site n) {P : Raw} (h : P ∈ Wick.allowedSpace n) :
    remainder U x P = 0 := by
  refine Submodule.span_induction (p := fun Q _ => remainder U x Q = 0) ?_ (map_zero _) ?_ ?_ h
  · rintro _ ⟨l,e,rfl⟩
    rw [remainder_apply,sub_eq_zero]
    exact wick_agree (site_supported U x) pairing_supported
      (List.Pairwise.imp (fun {_ _} d => matching U x d) e)
  · intro A B _ _ h k; rw [map_add,h,k,zero_add]
  · intro c A _ h; rw [map_smul,h,smul_zero]

theorem exact_site {a : ℝ} (ha : 0 < a) (U : Config n) (x : Site n)
    {P : Raw} (h : P ∈ Wick.allowedSpace n) :
    order (polyAt a U x P) = polyAt a U x (plainAt a P) + unitAt a P • (1 : Obs n) := by
  rw [site_formula ha,matching_zero U x (Wick.scaleBy_allowed ha _ h),map_zero,add_zero]

end ExactContacts

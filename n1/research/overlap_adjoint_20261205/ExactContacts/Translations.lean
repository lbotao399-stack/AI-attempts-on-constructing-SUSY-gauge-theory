import ExactContacts.SiteLaw

/-!
# Regular translates of finite sets of links, with the antiperiodic seam
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

open LatticeMove

def shift (z : Site n) : Move n := translate fun i => (coord z i).val

theorem shift_site (z x : Site n) : (shift z).site x = x + z := by
  apply site_ext
  intro i
  rw [show (shift z).site = shiftSite (fun j => ((coord z j).val:ℤ)) from rfl,coord_shift]
  have b : cls n ((coord z i).val:ℤ) = coord z i := by
    apply Fin.ext
    change (((coord z i).val:ℤ) % n).toNat = (coord z i).val
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (coord z i).isLt)]
    simp
  rw [b]
  fin_cases i <;> rfl

theorem shift_links (z : Site n) (l : Link n) : (shift z).links l = (l.1+z,l.2) := by
  change ((shift z).site l.1, l.2) = _
  rw [shift_site]

def displaced (s : Finset (Link n)) (z : Site n) := s.image (shift z).links

theorem displaced_card (s : Finset (Link n)) (z : Site n) :
    (displaced s z).card = s.card :=
  Finset.card_image_of_injective _ (shift z).links.injective

def cover (s : Finset (Link n)) (z : Site n) :=
  insert z ((s ×ˢ s).image fun p => p.1.1 + z - p.2.1)

omit [NeZero n] in
theorem cover_card (s : Finset (Link n)) (z : Site n) : (cover s z).card ≤ s.card^2+1 := by
  unfold cover
  exact Finset.card_insert_le _ _ |>.trans (Nat.add_le_add_right
    (Finset.card_image_le.trans_eq (by rw [Finset.card_product,pow_two])) _)

theorem far_disjoint {s : Finset (Link n)} {z w : Site n} (a : w ∉ cover s z) :
    Disjoint (displaced s z) (displaced s w) := by
  rw [Finset.disjoint_left]
  intro l b c
  obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp b
  obtain ⟨j,u,y⟩ := Finset.mem_image.mp c
  rw [shift_links,shift_links,Prod.mk.injEq] at y
  apply a
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨t,u⟩,?_⟩)
  exact (sub_eq_iff_eq_add').mpr y.1.symm

end ExactContacts.Fluctuation

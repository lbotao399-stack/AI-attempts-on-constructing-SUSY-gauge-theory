import WilsonPatch.Matching
import WilsonPatch.Marked

/-!
# An intrinsic reader using only bare four-row tests
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
open scoped ComplexConjugate
variable {n m k : ℕ}
variable [NeZero n] {A : Config n} {B : ℝ} {d : Band A B} {Z : Reading d m}

variable {u v : Fields n} {f g : Site n → ℝ}

theorem all_sites (p : Frame (missing d.F) u v) : read 1 1 u v = 2 := by
  have a := inner_eq_zero_symm.mp p.orth
  have b := inner_eq_zero_symm.mp p.skew
  have c := symplectic u v
  rw [p.skew,neg_zero] at c
  simp only [read,slotPair,grid_inner,inner_self_eq_norm_sq_to_K,
    p.first,p.second,a,b,c,field_anti]
  norm_num

def bare (A : Config n) (f g : Site n → ℝ) :=
  (barePair (plusKet n) (fineKet A) f g 1).re

/-- Half the unweighted ordered four-row test. No empty integral occurs here. -/
def volumeRead (A : Config n) := bare A 1 1 / 2

def normalized (A : Config n) (f g : Site n → ℝ) := bare A f g / volumeRead A

theorem absolute_pair (o : Ordered Z) (c : d.C₀ = 0)
    (space : occupied d.H = periodicSpace A) (T : BandSlope d)
    (sz : m + 4 = 6*n^4) (hz : Z.D.det ≠ 0) (p : Frame (missing d.F) u v)
    (pf : ∀ x, 0 ≤ f x) (pg : ∀ x, 0 ≤ g x) :
    bare A f g = ‖Z.D.det‖ * ‖read f g u v‖ := by
  obtain ⟨_,a,x⟩ := plus_choice n
  have y : ∃ l, ∃ z : Roster (occupied d.H) l, fineKet A = z.ket := by
    rw [space]
    exact fine_choice A
  obtain ⟨_,z,q⟩ := y
  rw [bare,x,q,←pair_norm_exact o c sz hz p.left p.right p.first p.second
    p.orth p.skew a z f g pf pg,exact_pair o c T p.left p.right,norm_mul]
  rfl

theorem volume_identification (o : Ordered Z) (c : d.C₀ = 0)
    (space : occupied d.H = periodicSpace A) (T : BandSlope d)
    (sz : m + 4 = 6*n^4) (hz : Z.D.det ≠ 0) (p : Frame (missing d.F) u v) :
    volumeRead A = ‖Z.D.det‖ := by
  have h : ∀ x : Site n, 0 ≤ (1 : Site n → ℝ) x := fun _ => zero_le_one
  rw [volumeRead,absolute_pair o c space T sz hz p h h,all_sites p]
  norm_num

theorem frame_identity (s : Selection) {K : ℕ} (g₀ : ready s B n K)
    (a : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    {t : ℝ} (ht : 0 < t) (small : 192*t ≤ s.ε)
    (c : d.C₀ = 0) (space : occupied d.H = periodicSpace A)
    (p : Frame (missing d.F) u v) :
    (t/(n:ℝ))^(6*n^4-4) ≤ volumeRead A ∧
    ∀ f g : Site n → ℝ, (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      normalized A f g = ‖read f g u v‖ := by
  obtain ⟨_,rank,_,inj,_⟩ := native_pair s g₀ d a
  have comm := d.transport
  rw [c,add_zero] at comm
  obtain ⟨m,Z,⟨o⟩⟩ := reading_exists d inj comm
  obtain ⟨T⟩ := band_slope g₀ d a
  have sz := (congrArg (fun x => x+4) (reading_size d Z).symm).trans rank
  have e := (ordered_volume s g₀ a ht small Z o).2.2
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h := (show 0 < (t/(n:ℝ))^(6*n^4-4) by positivity).trans_le e
  have hz : Z.D.det ≠ 0 := fun q => by rw [q,Complex.zero_re] at h;exact lt_irrefl _ h
  have r := volume_identification o c space T sz hz p
  refine ⟨?_,?_⟩
  · rw [r]
    exact e.trans (Complex.re_le_norm _)
  · intro f g pf pg
    rw [normalized,r,absolute_pair o c space T sz hz p pf pg,mul_div_cancel_left₀ _
      (norm_ne_zero_iff.mpr hz)]

#print axioms XuGap.MagneticGrid.WilsonPatch.all_sites
#print axioms XuGap.MagneticGrid.WilsonPatch.bare
#print axioms XuGap.MagneticGrid.WilsonPatch.volumeRead
#print axioms XuGap.MagneticGrid.WilsonPatch.normalized
#print axioms XuGap.MagneticGrid.WilsonPatch.absolute_pair
#print axioms XuGap.MagneticGrid.WilsonPatch.volume_identification
#print axioms XuGap.MagneticGrid.WilsonPatch.frame_identity

end XuGap.MagneticGrid.WilsonPatch

import TorusBridge
import PeriodChange
import SeamChoice
import Resonance

/-! Supply actual links on every representative of each of the 28 labels.
A period is measured at one arbitrary transverse position. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {N : Side}

def Labelled (b : Faces N) (l : Label) : Prop :=
  SymmetricFaces b ∧ (∀ x i, b x i i = false) ∧ CubeClosed b ∧
    ∃ x : Site N, periods b x = sheetBits (form l)

theorem sheet_label (N : Side) (l : Label) : Labelled (sheets (N:=N) (form l)) l := by
  refine ⟨sheets_sym N _ (form_sym l),?_,sheets_closed N _,0,sheets_periods _ _⟩
  intro x i
  simp [sheets,form_diag]

theorem to_sheet (b : Faces N) (l : Label) (h : Labelled b l) :
    ∃ z, changeFaces b z = sheets (form l) := by
  obtain ⟨sym,diag,cube,x,hx⟩ := h
  obtain ⟨n,hn⟩ := N
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ n =>
    obtain ⟨z,p,r,hp,dp⟩ := sheet_representative (n:=n) b sym diag cube
    have bits := (sheets_periods (N:=side n) p x).symm.trans
      ((congrArg (fun t : Faces (side n) => periods t x) r.symm).trans
        ((periods_change (N:=side n) b z x).trans hx))
    exact ⟨z,r.trans (congrArg sheets (sheetBits_injective p _ hp (form_sym l) dp (form_diag l) bits))⟩

theorem every_slice (b : Faces N) (l : Label) (h : Labelled b l) (x : Site N) :
    periods b x = sheetBits (form l) := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  rw [← periods_change b z x,hz,sheets_periods]

theorem unique_label (b : Faces N) (l l' : Label) (h : Labelled b l) (h' : Labelled b l') :
    l = l' :=
  bits_injective ((every_slice b l h 0).symm.trans (every_slice b l' h' 0))

theorem from_sheet (b : Faces N) (l : Label) (h : Labelled b l)
    (ev : fluxParity l = false) :
    ∃ z, b = changeFaces (faces (first l) (second l)) z := by
  obtain ⟨z,hz⟩ := to_sheet b l h
  rw [reconstruct_faces N l ev] at hz
  exact ⟨z,by rw [← hz,change_twice]⟩

theorem actual_witness (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (ev : fluxParity l = false) :
    ∃ U : Bkg N, (∀ x i j, corrected b U x i j = 1) ∧
      0 < gaugeDensity β b U ∧ U ∈ tsupport (gaugeDensity β b) ∧
      kernelDim U 0 = kernelDim (links (N:=N) (first l) (second l)) 0 := by
  obtain ⟨z,hz⟩ := from_sheet b l h ev
  rw [hz]
  refine ⟨flipLinks (links (first l) (second l)) z, ?_, ?_, ?_, ?_⟩
  · intro x i j
    rw [change_corrected,links_corrected]
  · rw [change_density]
    exact links_positive β N _ _
  · exact (change_support β _ z _).mpr (links_support β N _ _)
  exact change_kernel _ (links_cap N _ _) z 0

theorem regular_witness (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hl : regular l = true) :
    ∃ U : Bkg N, (∀ x i j, corrected b U x i j = 1) ∧
      0 < gaugeDensity β b U ∧ U ∈ tsupport (gaugeDensity β b) ∧ kernelDim U 0 = 0 := by
  have ev : fluxParity l = false := by
    simp only [regular,Bool.and_eq_true,Bool.not_eq_true'] at hl
    exact hl.1
  obtain ⟨U,hc,p,s,k⟩ := actual_witness β b l h ev
  exact ⟨U,hc,p,s,k.trans (flat_nullity N _ _ (clear_seams l hl))⟩

theorem regular_massless (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hl : regular l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    (partition β b e 0).im = 0 ∧ 0 < (partition β b e 0).re := by
  obtain ⟨U,_,_,s,k⟩ := regular_witness β b l h hl
  constructor
  · rw [← partition_eval β _ h.1 n even,← Polynomial.coeff_zero_eq_eval_zero]
    exact (partition_coeff_nonnegative β _ h.1 n even e 0).1
  exact (massless_iff β b h.1 n even e).mpr ⟨U,s,k⟩

theorem exceptional_witness (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hl : exceptional l = true) :
    ∃ U : Bkg N, (∀ x i j, corrected b U x i j = 1) ∧
      0 < gaugeDensity β b U ∧ U ∈ tsupport (gaugeDensity β b) ∧ kernelDim U 0 = 4 := by
  have ev : fluxParity l = false := by
    simp only [exceptional,Bool.and_eq_true,Bool.not_eq_true'] at hl
    exact hl.1.1
  obtain ⟨U,hc,p,s,k⟩ := actual_witness β b l h ev
  obtain ⟨c,hp,ho⟩ := resonant_seams l hl
  exact ⟨U,hc,p,s,k.trans (one_resonance N _ _ c hp ho)⟩

/-- At a cut, the flat witness suffices for a strictly positive integrated
quadratic coefficient. Its minimality in the integral is not asserted. -/
theorem exceptional_quadratic (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (hl : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    0 < ((partitionPoly β b e).coeff 2).re := by
  obtain ⟨U,_,_,s,k⟩ := exceptional_witness β b l h hl
  rw [partition_coeff β b h.1 n even]
  apply supported_positive β b _ (coeff_cont β b h.1 n even e 2)
    (fun V hv => (coeff_nonnegative e V (support_cap β b h.1 V hv) n even 2).2) U s
  have p := coeff_leading e U (support_cap β b h.1 U s) n even
  rw [show zeroPairs U = 2 by rw [zeroPairs,k]] at p
  exact p

theorem positive_mass (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (ev : fluxParity l = false) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (m : ℝ) (hm : 0 < m) :
    (partition β b e m).im = 0 ∧ 0 < (partition β b e m).re := by
  obtain ⟨U,_,_,s,_⟩ := actual_witness β b l h ev
  refine ⟨?_, partition_positive β _ h.1 n even e m hm U s⟩
  apply supported_real β b _ (vacuum_cont β b h.1 n even e m)
  intro V hv
  have cap := support_cap β b h.1 V hv
  obtain ⟨z,hz⟩ := resolve e V cap
  rw [vacuum_paired e V cap n even z hz,paired_real,Complex.ofReal_im]

#print axioms sheet_label
#print axioms to_sheet
#print axioms every_slice
#print axioms unique_label
#print axioms from_sheet
#print axioms actual_witness
#print axioms regular_witness
#print axioms regular_massless
#print axioms exceptional_witness
#print axioms exceptional_quadratic
#print axioms positive_mass
end Actual1655.EvenFlux

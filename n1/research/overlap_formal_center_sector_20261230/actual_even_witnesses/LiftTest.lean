import ExternalEven
import CutLabels
import CutPath
import CutSpin
import SmallRank
import ParityNear

/-! Reduction of the seven cut obstructions to one nonzero spin entry.
No second variation or sector-wide index congruence is presumed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

open Filter Topology
variable {N : Side}

theorem local_test (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (U : Bkg N) (X : Plane N)
    (hu : 0 < gaugeDensity β b U) (hk : kernelDim U 0 = 4)
    (hr : (shifted X U).det ≠ 0) :
    ∀ᶠ V in 𝓝 U, (shifted X V).det ≠ 0 ∧
      (kernelDim V 0 = 0 ∨ kernelDim V 0 = 4) ∧ (kernelDim V 0 = 0 ↔ small X V ≠ 0) := by
  filter_upwards [shifted_near β b sym X U hu hr,
    nullity_near β b sym n even e U hu hk] with V hv h
  refine ⟨hv.2,h,?_,?_⟩
  · intro k eq
    rw [kernelDim_small X V hv.2,eq] at k
    simp [SpinIdx] at k
  exact fun ne => h.resolve_right (fun four => ne ((small_rank X V hv.2).2 four))

def blockL (l : Label) := (cutData l).1
def axisA (l : Label) := (cutData l).2.1
def axisB (l : Label) := (cutData l).2.2
def sideL (l : Label) (i : Axis) := decide (i ∈ blockL l)
def sideR (l : Label) (i : Axis) := !(sideL l i)
def curve (N : Side) (l : Label) := cutPath (N:=N) (sideR l) (sideL l) (axisA l) (axisB l)
def cutBasis (N : Side) (l : Label) : Plane N :=
  fiber (0,2) (effective (sideR l) (sideL l) 2) (0 : Site N)
def reduced (N : Side) (l : Label) (t : ℝ) : Op SpinIdx :=
  small (cutBasis N l) (curve N l t)

theorem cut_spec (l : Label) (exc : exceptional l = true) :
    ((blockL l).card = 1 ∨ (blockL l).card = 2) ∧
    axisA l ∉ blockL l ∧ axisB l ∉ blockL l ∧ axisA l ≠ axisB l ∧
    ∀ i j, form l i j = cutForm (blockL l) i j := by
  have p := cut_data_valid l exc
  unfold blockL axisA axisB
  generalize cutData l = triple at p ⊢
  rcases triple with ⟨L,a,b⟩
  exact p

theorem cut_table (N : Side) (l : Label) (exc : exceptional l = true) :
    sheets (N:=N) (form l) = faces (sideR l) (sideL l) := by
  have eq := funext (fun i => funext ((cut_spec l exc).2.2.2.2 i))
  rw [eq]
  exact cut_faces N (blockL l)

theorem cut_regularized (N : Side) (l : Label) (exc : exceptional l = true) :
    kernelDim (curve N l 0) 0 = 4 ∧
    (shifted (cutBasis N l) (curve N l 0)).det ≠ 0 ∧ reduced N l 0 = 0 := by
  obtain ⟨hp,hq⟩ := cut_effective _ (cut_spec l exc).1
  obtain ⟨hu,hd,he,ht⟩ := resonance_frame N (sideR l) (sideL l) 2 hp hq
  rw [reduced,curve,cutPath_zero]
  exact ⟨one_resonance N _ _ 2 hp hq,regularized _ _ hu hd he ht⟩

theorem cut_near (β : ℝ) (l : Label) (exc : exceptional l = true)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ),
      0 < gaugeDensity β (sheets (form l)) (curve N l t) ∧
      (∃ i, corrected (sheets (form l)) (curve N l t) 0 i (axisB l) ≠ 1) ∧
      (shifted (cutBasis N l) (curve N l t)).det ≠ 0 ∧
      (kernelDim (curve N l t) 0 = 0 ∨ kernelDim (curve N l t) 0 = 4) ∧
      (kernelDim (curve N l t) 0 = 0 ↔ reduced N l t ≠ 0) := by
  obtain ⟨sz,ha,hb,hab,_⟩ := cut_spec l exc
  have hn : 2 ≤ N.val := by
    have q : 0 < N.val := N.property
    rw [even] at q ⊢
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (blockL l).card by omega)
  obtain ⟨hk,hr,_⟩ := cut_regularized N l exc
  rw [cut_table N l exc]
  have pos : 0 < gaugeDensity β (faces (sideR l) (sideL l)) (curve N l 0) := by
    rw [curve,cutPath_zero]
    exact links_positive β N _ _
  have p := local_test β _ (faces_sym _ _ _) n even e _ _ pos hk hr
  have hc : Tendsto (curve N l) (𝓝[≠] (0:ℝ)) (𝓝 (curve N l 0)) :=
    (cutPath_cont N _ _ _ _).continuousWithinAt
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℝ), |t| < Real.pi :=
    (show Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 |(0:ℝ)|) from
      continuous_abs.continuousWithinAt).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [hc.eventually p,ht,self_mem_nhdsWithin,
    (cutPath_positive β N (sideR l) (sideL l) (axisA l) (axisB l)).filter_mono
      nhdsWithin_le_nhds] with t ht' hlt hne hpos
  refine ⟨hpos,⟨i,?_⟩,ht'⟩
  exact cutPath_nonflat N hn _ _ _ _ i hab (ne_of_mem_of_not_mem hi ha)
    (ne_of_mem_of_not_mem hi hb) (decide_eq_true hi) t hne hlt

theorem cut_positive_of_frequent (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (exc : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (nz : ∃ᶠ t in 𝓝[≠] (0:ℝ), reduced N l t ≠ 0) :
    0 < (partition β b e 0).re := by
  obtain ⟨t,ne,hs,_,_,_,iff⟩ := (nz.and_eventually (cut_near β l exc n even e)).exists
  obtain ⟨z,hz⟩ := to_sheet b l h
  rw [← change_partition β b h.1 n even e z,hz]
  exact (massless_iff β _ (sheet_label N l).1 n even e).mpr
    ⟨_,subset_closure (Function.mem_support.mpr hs.ne'),iff.mpr ne⟩

theorem cut_positive_of_entry (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (exc : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (i j : SpinIdx) (nz : ∃ᶠ t in 𝓝[≠] (0:ℝ), reduced N l t i j ≠ 0) :
    0 < (partition β b e 0).re := by
  apply cut_positive_of_frequent β b l h exc n even e
  exact nz.mono (fun _ ne z => ne (by rw [z]; rfl))

theorem cut_positive_of_limit (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (exc : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (lim : Tendsto (fun t : ℝ => ((t:ℂ)^2)⁻¹ • reduced N l t) (𝓝[≠] 0)
      (𝓝 (cutS2 N (blockL l) (axisA l) (axisB l)))) :
    0 < (partition β b e 0).re := by
  have hn : 2 ≤ N.val := by
    have q : 0 < N.val := N.property
    rw [even] at q ⊢
    omega
  have sz := (cut_spec l exc).1
  have hL := Finset.card_pos.mp (show 0 < (blockL l).card by omega)
  have det := cutS2_det N _ (axisA l) (axisB l) hn hL
  have ne : cutS2 N (blockL l) (axisA l) (axisB l) ≠ 0 := by
    intro z
    rw [z,Matrix.det_zero] at det
    exact det rfl
  apply cut_positive_of_frequent β b l h exc n even e
  apply Eventually.frequently
  filter_upwards [lim.eventually (eventually_ne_nhds ne)] with t ht
  intro z
  exact ht (by rw [z,smul_zero])

/-- Only a single scalar limit is needed. The side-two test in jet.py
uses the same entry for all seven cuts. -/
theorem cut_positive_of_scalar (β : ℝ) (b : Faces N) (l : Label) (h : Labelled b l)
    (exc : exceptional l = true) (n : ℕ) (even : N.val = 2*n) (e : Order N)
    (w : ℂ) (hw : w ≠ 0)
    (lim : Tendsto (fun t : ℝ => ((t:ℂ)^2)⁻¹ * reduced N l t 0 2)
      (𝓝[≠] 0) (𝓝 w)) : 0 < (partition β b e 0).re := by
  apply cut_positive_of_entry β b l h exc n even e 0 2
  apply Eventually.frequently
  filter_upwards [lim.eventually (eventually_ne_nhds hw)] with t ht
  intro z
  exact ht (by rw [z,mul_zero])

#print axioms local_test
#print axioms cut_spec
#print axioms cut_table
#print axioms cut_regularized
#print axioms cut_near
#print axioms cut_positive_of_frequent
#print axioms cut_positive_of_entry
#print axioms cut_positive_of_limit
#print axioms cut_positive_of_scalar
end Actual1655.EvenFlux

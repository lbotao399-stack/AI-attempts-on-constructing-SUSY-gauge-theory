import YM.CF.Continuum.Algebra
import YM.CF.Reed.Dance
import YM.CF.Pastry.Works
import YM.CF.Spire.Stand
import YM.CF.Scree.Locus
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Actual original Buffered.Mark declaration prefix: literal
same Fine, withinM, basis, creation/removal and Bochner support
lemmas. Does not import or claim full Buffered.Mark. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Buffered
open Function Fock NormedSpace SU Lat Lattice Finset Cube Spire MeasureTheory Branch Reflect Window Wilson Rush Peaks Scroll
open Phase Skye Pastry Tulip Dial Paige Push.SectorMeasure Scree RG
open Reed (Fine think)
open scoped Topology BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
section
variable {I : Type*} [LinearOrder I] [Fintype I] {s t : Finset I} {b : Bool}
lemma fine_neg {P : FC I} (p : Fine s t b P) : Fine s t b (-P) := by simpa using p.scale (-1)
lemma fine_rsmul (c : ℝ) {P : FC I} (p : Fine s t b P) : Fine s t b (c • P) := by simpa using p.scale c
lemma fine_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {f : X → FC I} (p : ∀ᵐ x ∂μ, Fine s t b (f x)) : Fine s t b (∫ x, f x ∂μ) := by
  by_cases h : Integrable f μ
  · let Q : Submodule ℂ (FC I) :=
      { carrier := {A | Fine s t b A}
        zero_mem' := Fine.empty _
        smul_mem' := fun c x (p : Fine _ _ _ x) => p.scale c
        add_mem' := fun {x y} p q => Fine.add p q }
    let T := Q.restrictScalars ℝ
    exact T.convex.integral_mem T.closed_of_finiteDimensional (show ∀ᵐ x ∂μ, f x ∈ T from p) h
  rw [integral_undef h]; apply Fine.empty

-- Matter support expressed on kets with signed frames.
abbrev withinM (s : Finset I) (x : Ket I) := acts (cutM s) x = x
lemma within_test (s : Finset I) (x : Ket I) : withinM s x ↔ ∀ i, i ∉ s → x.ofLp i = 0 := by
  constructor
  · intro h i g; nth_rw 1 [← h]; rw [cut_apply,if_neg g]
  intro h; apply PiLp.ext; intro i; rw [cut_apply]; split; rfl; next v=> exact (h i v).symm
lemma within_basis (s : Finset I) (i : I) (h : i ∈ s) : withinM s (basisKet i) := by unfold withinM; rw [cut_basis,if_pos h]
lemma within_univ (x : Ket I) : withinM univ x := (within_test ..).mpr (by simp)
lemma within_compl {x : Ket I} : withinM sᶜ x ↔ acts (cutM s) x = 0 := by rw [withinM,dim_cut,act_sub,act_one]; simp
lemma fine_create (x : Ket I) (h : withinM s x) (v : withinM t x) : Fine s t true (create x) := by
  rw [create_def]; refine Fine.sumF _ _ fun i _=> ?_; by_cases p : i ∈ s; swap
  · rw [(within_test ..).mp h i p,zero_smul]; exact .empty _
  by_cases q : i ∈ t; swap
  · rw [(within_test ..).mp v i q,zero_smul]; exact .empty _
  rw [← show (think s).term i=put i from if_pos p]; exact (Fine.seed i q).scale _
lemma fine_remove (x : Ket I) (h : withinM sᶜ x) (v : withinM t x) : Fine s t true (Fock.remove x) := by
  rw [remove_def]; refine Fine.sumF _ _ fun i _=> ?_; by_cases p : i ∈ sᶜ; swap
  · rw [(within_test ..).mp h i p,star_zero,zero_smul]; exact .empty _
  by_cases q : i ∈ t; swap
  · rw [(within_test ..).mp v i q,star_zero,zero_smul]; exact .empty _
  exact (show Fine s t true (takeF i) from by
    have w :=Fine.seed (s:=s) i q; rw [show (think s).term i= -takeF i from if_neg (mem_compl.mp p)] at w; simpa using fine_neg w).scale _
end
end YM.CF.Buffered
#print axioms YM.CF.Buffered.fine_integral
#print axioms YM.CF.Buffered.fine_create
#print axioms YM.CF.Buffered.fine_remove

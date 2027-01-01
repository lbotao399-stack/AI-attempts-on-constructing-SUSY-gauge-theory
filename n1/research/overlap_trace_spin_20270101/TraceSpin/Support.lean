import TraceSpin.Conserved
import MassScalar.Early

/-! The first current variation supplies the missing level bound. Scalar covariance passes through the anti-linear mirror at the selected label. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
namespace TraceSpin

variable {P : Programme} {E : Euclid P} {n : Names}

theorem degree {T : Theory} {a : ℝ} {r : ℂ} (h : ThreeT (Action.withNumbers T a r 0)) (φb : T.φb ∈ T.dim 6) (Rd : ∀ μ, T.R μ ∈ T.dim 6)
    (d : ∀ α k, ∀ V ∈ T.dim k, T.δ α V ∈ T.dim (k + 1) ∧ T.δb α V ∈ T.dim (k + 1)) (μ γ) : T.J μ γ ∈ T.dim 7 := by
  refine LatticeDag.Charges.mem_of_components (X := fun μ => T.J μ γ) _ (fun β β' => ?_) μ
  have e : T.δ γ (T.bi T.R β β') = T.bi (fun μ => T.J μ γ) β β' - (4 * r / 3 * eps γ β) • T.lamb β' := h.δR γ β β'
  change T.bi (fun μ => T.J μ γ) β β' ∈ _
  rw [← sub_add_cancel (T.bi (fun μ => T.J μ γ) β β') ((4 * r / 3 * eps γ β) • T.lamb β'), ← e]
  exact add_mem (d γ 6 _ (LatticeDag.Charges.bi_mem _ Rd _ _)).1 (Submodule.smul_mem _ _ (d β' 6 _ φb).2)

theorem spin_half (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (named : Named P n) (dims : NameDims n) (h : ThreeMultiplet P)
    (rot : LatticeRotations E) (curr : QuarterCurrent n) (frame : ShortDistanceFrame freeM P) :
    CurrentSpinHalf P := by
  refine currentSpinHalf rot (built l c ch) named curr (fun s e => ?_) frame
  obtain ⟨_,_,w⟩ := h s e
  obtain ⟨u,v,d⟩ := dims_of_names (built l c ch s) (named s) dims
  exact degree w u.2 v d

theorem reflected_scalar (l : LatticeFacts P E) (c : ClosedLeaves) (ch : Chosen P E)
    (mir : MirrorNames P) (s : Selection P.R) (e : EnergyZero (P.limit s).T)
    (u : ∀ g, (P.limit s).T.rot g (P.limit s).T.φ = (P.limit s).T.φ)
    (g : SL2 × SL2) :
    (P.limit s).T.rot g (P.limit s).T.φb = (P.limit s).T.φb := by
  obtain ⟨A,B⟩ := g
  have R := built l c ch s
  have rel (V) : (P.limit s).T.star ((P.limit s).T.rot (conjM B,conjM A) V) =
      (P.limit s).T.rot (A,B) ((P.limit s).T.star V) := by
    obtain ⟨V,rfl⟩ := R.onto V
    rw [R.rot,R.star,R.star,R.rot]
    exact (null_iff R _ _).1 ((l.rot s).star_rot (conjM B) (conjM A) A B
      (by ext; simp [conjM]) (by ext; simp [conjM]) V)
  obtain ⟨b,bn,he⟩ := (mir s e).φ
  have k := rel (P.limit s).T.φ
  rw [u,he,map_smul] at k
  exact (smul_right_injective _ bn k).symm

end TraceSpin

#print axioms TraceSpin.degree
#print axioms TraceSpin.spin_half
#print axioms TraceSpin.reflected_scalar

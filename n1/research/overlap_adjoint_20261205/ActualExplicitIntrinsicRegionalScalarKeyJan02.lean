import ActualExplicitSelectedScalarRootRebindJan02
import B7ActualOldNativeCoarseSelectedPost432
import Mathlib.Data.Finset.Powerset

/-! A regional scalar occurrence has an immutable physical owner and
an original centered parent/root I-path. The sampled region rank is
only its local evaluator index. The potential scalar bank below is a
shape, not an additional numerical coefficient source. -/

noncomputable section
namespace Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02
open OriginalActualCompletePathMatrix948

variable {T Seed : Type} [Fintype Seed] [DecidableEq Seed]

abbrev OwnerKey (Seed : Type) := {s : Finset Seed // s.Nonempty}

/-- Full potential owner collection, independent of selected sectors. -/
def ownerFinite : Fintype (OwnerKey Seed) := by
  classical
  exact Fintype.ofFinite _

variable (B R : PathMatrix T T)

/-- This inert bank only supplies actual fixed potential scalar labels.
The base labels are exactly the original bank; each possible owner
carries the same original parent path. Do not evaluate coefficients
from this bank in the physical integrand. -/
def intrinsicScalarShape : PathMatrix T T where
  Path i j := B.Path i j ⊕ (OwnerKey Seed × R.Path i j)
  finite i j := by
    letI := B.finite i j
    letI := R.finite i j
    letI : Fintype (OwnerKey Seed) := ownerFinite
    infer_instance
  coef _ _ _ := 0
  weight i j p := match p with
    | .inl p => B.weight i j p
    | .inr p => R.weight i j p.2
  weight_nonneg i j p := by
    cases p with
    | inl p => exact B.weight_nonneg i j p
    | inr p => exact R.weight_nonneg i j p.2

variable {q : ℕ} (P : Fin q → PathMatrix T T)
variable (owner : Fin q ↪ OwnerKey Seed)
variable (iso : ∀ u i j, (P u).Path i j ≃ R.Path i j)

/-- Keep the true original base/region paths, merely erase the movable
regional rank in favor of the actual raw owner component. -/
def encodeScalar (i j : T) :
    (B.Path i j ⊕ (Σ u : Fin q, (P u).Path i j)) ↪
      (intrinsicScalarShape (Seed:=Seed) B R).Path i j where
  toFun p := match p with
    | .inl p => .inl p
    | .inr p => .inr (owner p.1, iso p.1 i j p.2)
  inj' := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Sum.inl.inj h)
      | inr y => cases h
    | inr x =>
      cases y with
      | inl y => cases h
      | inr y =>
        have e := Sum.inr.inj h
        have hu : x.1=y.1 := owner.injective (congrArg Prod.fst e)
        rcases x with ⟨u,x⟩
        rcases y with ⟨v,y⟩
        dsimp at hu
        subst v
        have hp : x=y := (iso u i j).injective (congrArg Prod.snd e)
        subst y
        rfl

theorem encodeScalarRange (i j : T)
    (p : (intrinsicScalarShape (Seed:=Seed) B R).Path i j) :
    p ∈ Set.range (encodeScalar B R P owner iso i j) ↔
      match p with
      | .inl _ => True
      | .inr p => p.1 ∈ Set.range owner := by
  cases p with
  | inl p =>
    constructor
    · intro _; trivial
    · intro _; exact ⟨.inl p,rfl⟩
  | inr p =>
    constructor
    · rintro ⟨v,hv⟩
      cases v with
      | inl v => cases hv
      | inr v => exact ⟨v.1,congrArg Prod.fst (Sum.inr.inj hv)⟩
    · rintro ⟨u,hu⟩
      refine ⟨.inr ⟨u,(iso u i j).symm p.2⟩,?_⟩
      change Sum.inr (owner u,iso u i j ((iso u i j).symm p.2)) = _
      simp [hu]

/-- Original coefficient evaluation is by the dependent inverse,
never by the inert bank. Structural absence is exactly no such region
on this primary sector. No choice of a default regional rank at q=0. -/
def decodeScalar (i j : T)
    (p : (intrinsicScalarShape (Seed:=Seed) B R).Path i j)
    (hp : p ∈ Set.range (encodeScalar B R P owner iso i j)) :
    B.Path i j ⊕ (Σ u : Fin q, (P u).Path i j) :=
  Classical.choose hp

theorem decodeScalar_encode (i j : T)
    (v : B.Path i j ⊕ (Σ u : Fin q, (P u).Path i j)) :
    decodeScalar B R P owner iso i j (encodeScalar B R P owner iso i j v) ⟨v,rfl⟩=v :=
  (encodeScalar B R P owner iso i j).injective (Classical.choose_spec ⟨v,rfl⟩)

/-! Literal actual parent-bank specialization. The field argument
is irrelevant to the original R/J path shape, including actual root
equalities and dependent keep membership. -/
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432

variable {N M : ℕ+}
variable (tensor : ActualStationaryScalarTensor N)
variable (keepR : Finset (ScalarRootKey N)) (keepJ : Finset (UnitRootKey N))
variable (a : ℝ) (gaugeHs : List ActualOrdinaryHistoryStep) (σ : ℝ)
variable (s : ActualSmoothOccupiedStep) (cutF : Paper.Lattice N) (cutC : Paper.Lattice M)

def referenceParentShape : PathMatrix (Slot M) (Slot M) :=
  explicitScalarParentBank
    (explicitIBank tensor (fun _=>1) keepR keepJ cutF 1 a gaugeHs σ)
    s cutF cutC

variable (Fσ Vstar : Paper.GaugeField N)
variable (regionOf : ActualMidStoredLink432 N → Option (Fin q))

def actualParentShapeIso (u : Fin q) (i j : Slot M) :
    (regionalParentDifference tensor keepR keepJ a gaugeHs σ s cutF cutC
      Fσ Vstar regionOf u).Path i j ≃
    (referenceParentShape tensor keepR keepJ a gaugeHs σ s cutF cutC).Path i j :=
  Equiv.refl _

/-- No field equality or numerical zero claim. Both sides enumerate
exactly the same original R/J root paths at the same parent. -/
theorem actualParentShapeWeight (u : Fin q) (i j : Slot M)
    (p : (regionalParentDifference tensor keepR keepJ a gaugeHs σ s cutF cutC
      Fσ Vstar regionOf u).Path i j) :
    (referenceParentShape tensor keepR keepJ a gaugeHs σ s cutF cutC).weight i j
      (actualParentShapeIso tensor keepR keepJ a gaugeHs σ s cutF cutC Fσ Vstar regionOf u i j p) =
    (regionalParentDifference tensor keepR keepJ a gaugeHs σ s cutF cutC
      Fσ Vstar regionOf u).weight i j p := rfl

end Step17Source.Occupied.IntrinsicRegionalScalarKeyJan02

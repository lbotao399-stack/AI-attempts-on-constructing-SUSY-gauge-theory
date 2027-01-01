import LatticeDag.SectorNodes
import LatticeDag.Ring

/-!
# The common scalar coefficient and the sector-dependent linear term

A sector mean applied to a coefficient is one fixed linear functional
on all labels, even when the coefficient depends on the distance.
Only the field-at-a-point theorem is used. The vacuum need not be unique.
-/

noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace SectorGap.Micro

variable {T : Theory} {D : Decomposition T}

def Mean (T : Theory) (ℓ : T.L →ₗ[ℂ] ℂ) : Prop :=
  ∀ V : T.L, ∀ e : ℕ → Test, ShrinksTo 0 e →
    Tendsto (fun j => ⟪(T.Ω : T.H),(T.field V (e j) T.Ω : T.H)⟫_ℂ)
      atTop (𝓝 (ℓ V))

theorem exists_mean (fp : FieldAtPoint) (h : Operators T) :
    ∃ ℓ, Mean T ℓ := by
  choose m hm using fun V => fp T h.fields h.relativity.spectrum V T.Ω T.Ω
  obtain ⟨e,he⟩ := exists_shrinks (0 : E4)
  have add (V W) : m (V+W) = m V + m W := by
    refine tendsto_nhds_unique (hm _ e he)
      (((hm V e he).add (hm W e he)).congr fun j => ?_)
    simp only [map_add,LinearMap.add_apply,Submodule.coe_add,inner_add_right]
  have mul (z : ℂ) (V) : m (z • V) = z • m V := by
    refine tendsto_nhds_unique (hm _ e he)
      (((hm V e he).const_mul z).congr fun j => ?_)
    simp only [map_smul,LinearMap.smul_apply,Submodule.coe_smul,inner_smul_right]
  exact ⟨⟨⟨m,add⟩,mul⟩,hm⟩

def mean (T : Theory) : T.L →ₗ[ℂ] ℂ := by
  classical
  exact if e : ∃ ℓ, Mean T ℓ then e.choose else 0

theorem mean_limit (fp : FieldAtPoint) (h : Operators T) : Mean T (mean T) := by
  classical
  have e := exists_mean fp h
  rw [mean,dif_pos e]
  exact e.choose_spec

open LatticeDag.Ring

theorem points (fp : FieldAtPoint) (pc : ProductsConverge) (h : Operators T)
    {x y : E4} (hx : x 0 = y 0) (ne : x ≠ y) (V W U : T.L) :
    (∃ B, IsPair T V W x y B) ∧ (∃ b, IsPoint T U b) := by
  constructor
  · choose K _ hK using fun v w => pc T h.fields h.locality h.relativity.spectrum V W v w
    exact ⟨fun w v => K v w (x,y),fun f g hf hg v w => hK v w x y hx ne f g hf hg⟩
  · choose c hc using fun v w => fp T h.fields h.relativity.spectrum U v w
    exact ⟨fun w v => c v w,fun e he v w => hc v w e he⟩

end SectorGap.Micro

#print axioms SectorGap.Micro.exists_mean
#print axioms SectorGap.Micro.mean_limit
#print axioms SectorGap.Micro.points

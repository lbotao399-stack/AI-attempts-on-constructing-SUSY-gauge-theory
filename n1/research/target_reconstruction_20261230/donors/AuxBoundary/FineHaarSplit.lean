import AuxBoundary.FineWilsonFactor

/-! Copy of `n1/research/overlap_actual_source_20261231/auxiliary-boundary/FineHaarSplit.lean` by Renko6626 (commit `fd26954ee`);
only the module names and the namespace (`Step18Aux.Boundary` there) are changed. -/

/-! Exact finite product-Haar disintegration, by splitting the actual link
index type twice. Boundary variables occur once. No conditioning on a
measure-zero gauge slice and no effective coarse law. -/
set_option autoImplicit false
noncomputable section
namespace AuxBoundary
open Paper MeasureTheory
open scoped Topology ENNReal

abbrev BLinks (N : ℕ+) (axis : Fin 4) := {e : FineLink N // linkTag axis e=.boundary}
abbrev ILinks (N : ℕ+) (axis : Fin 4) := {e : FineLink N // ¬linkTag axis e=.boundary}
abbrev PLinks (N : ℕ+) (axis : Fin 4) := {e : ILinks N axis // linkTag axis e.val=.plus}
abbrev MLinks (N : ℕ+) (axis : Fin 4) := {e : ILinks N axis // ¬linkTag axis e.val=.plus}

abbrev BField (N : ℕ+) (axis : Fin 4) := BLinks N axis→SU2
abbrev PField (N : ℕ+) (axis : Fin 4) := PLinks N axis→SU2
abbrev MField (N : ℕ+) (axis : Fin 4) := MLinks N axis→SU2
abbrev SplitField (N : ℕ+) (axis : Fin 4) := BField N axis × (PField N axis × MField N axis)

def boundarySplit (N : ℕ+) (axis : Fin 4) : GaugeField (N*2) ≃ᵐ SplitField N axis :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineLink N=>SU2)
    (fun e=>linkTag axis e=.boundary)).trans
  ((MeasurableEquiv.refl (BField N axis)).prodCongr
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ILinks N axis=>SU2)
      (fun e=>linkTag axis e.val=.plus)))

def bHaar (N : ℕ+) (axis : Fin 4) : Measure (BField N axis) := Measure.pi (fun _=>haar)
def pHaar (N : ℕ+) (axis : Fin 4) : Measure (PField N axis) := Measure.pi (fun _=>haar)
def mHaar (N : ℕ+) (axis : Fin 4) : Measure (MField N axis) := Measure.pi (fun _=>haar)

instance (N : ℕ+) (axis : Fin 4) : IsProbabilityMeasure (bHaar N axis) := by unfold bHaar; infer_instance
instance (N : ℕ+) (axis : Fin 4) : IsProbabilityMeasure (pHaar N axis) := by unfold pHaar; infer_instance
instance (N : ℕ+) (axis : Fin 4) : IsProbabilityMeasure (mHaar N axis) := by unfold mHaar; infer_instance

/-- The original full product Haar is pushed to the product of precisely
the common boundary and the two separate slab link factors. -/
theorem boundarySplit_preserving (N : ℕ+) (axis : Fin 4) :
    MeasurePreserving (boundarySplit N axis) (gaugeMeasure (N*2))
      ((bHaar N axis).prod ((pHaar N axis).prod (mHaar N axis))) := by
  let μ : Measure (ILinks N axis→SU2) := Measure.pi (fun _=>haar)
  have h₁ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : FineLink N=>SU2) (fun e=>linkTag axis e=.boundary))
      (gaugeMeasure (N*2)) ((bHaar N axis).prod μ) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : FineLink N=>haar) (fun e=>linkTag axis e=.boundary)
  have h₂ : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ILinks N axis=>SU2) (fun e=>linkTag axis e.val=.plus))
      μ ((pHaar N axis).prod (mHaar N axis)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : ILinks N axis=>haar) (fun e=>linkTag axis e.val=.plus)
  exact ((MeasurePreserving.id (bHaar N axis)).prod h₂).comp h₁

def merge {N : ℕ+} {axis : Fin 4} (G : BField N axis) (x : PField N axis) (y : MField N axis) :
    GaugeField (N*2) := (boundarySplit N axis).symm (G,x,y)

theorem merge_boundary {N : ℕ+} {axis : Fin 4}
    (G : BField N axis) (x : PField N axis) (y : MField N axis)
    (e : FineLink N) (he : linkTag axis e=.boundary) :
    merge G x y e=G ⟨e,he⟩ := by
  exact congrArg (fun z : SplitField N axis => z.1 ⟨e,he⟩)
    ((boundarySplit N axis).apply_symm_apply (G,x,y))

theorem merge_plus {N : ℕ+} {axis : Fin 4}
    (G : BField N axis) (x : PField N axis) (y : MField N axis)
    (e : FineLink N) (he : linkTag axis e=.plus) :
    merge G x y e=x ⟨⟨e,by simp [he]⟩,he⟩ := by
  exact congrArg (fun z : SplitField N axis => z.2.1 ⟨⟨e,by simp [he]⟩,he⟩)
    ((boundarySplit N axis).apply_symm_apply (G,x,y))

theorem merge_minus {N : ℕ+} {axis : Fin 4}
    (G : BField N axis) (x : PField N axis) (y : MField N axis)
    (e : FineLink N) (he : linkTag axis e=.minus) :
    merge G x y e=y ⟨⟨e,by simp [he]⟩,by simp [he]⟩ := by
  exact congrArg (fun z : SplitField N axis => z.2.2 ⟨⟨e,by simp [he]⟩,by simp [he]⟩)
    ((boundarySplit N axis).apply_symm_apply (G,x,y))

/-- Concrete integration identity in iterated product-Haar form: exactly
one boundary integral, two independent halves. No hidden normalization.
The displayed integrability is the actual integral's needed hypothesis. -/
theorem integral_boundarySplit {N : ℕ+} (axis : Fin 4)
    (f : GaugeField (N*2)→ℂ) (hf : Integrable f (gaugeMeasure (N*2))) :
    (∫ U,f U ∂gaugeMeasure (N*2)) =
      ∫ G, ∫ x, ∫ y, f (merge (axis:=axis) G x y) ∂mHaar N axis ∂pHaar N axis ∂bHaar N axis := by
  let e := boundarySplit N axis
  have h := (boundarySplit_preserving N axis).symm e
  have hcomp : Integrable (fun z : SplitField N axis=>f (e.symm z))
      ((bHaar N axis).prod ((pHaar N axis).prod (mHaar N axis))) :=
    (h.integrable_comp_emb e.symm.measurableEmbedding).mpr hf
  calc
    _ = ∫ z : SplitField N axis,f (e.symm z) ∂(bHaar N axis).prod ((pHaar N axis).prod (mHaar N axis)) :=
      (h.integral_comp' f).symm
    _ = _ := by
      rw [integral_prod _ hcomp]
      apply integral_congr_ae
      filter_upwards [hcomp.prod_right_ae] with G hG
      rw [integral_prod _ hG]
      rfl

/-- The separate physical weights are constructed using an arbitrary
completion by identity links on the unused slab(s). Independence of
that completion is a theorem of actual plaquette geometry. -/
def W0 {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ) (G : BField N axis) : ℝ :=
  slabWeight axis .boundary β c (merge G (fun _=>1) (fun _=>1))

def Wplus {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (G : BField N axis) (x : PField N axis) : ℝ :=
  slabWeight axis .plus β c (merge G x (fun _=>1))

def Wminus {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (G : BField N axis) (y : MField N axis) : ℝ :=
  slabWeight axis .minus β c (merge G (fun _=>1) y)

theorem weight_merge {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (G : BField N axis) (x : PField N axis) (y : MField N axis) :
    wilsonWeight β c (merge G x y) = W0 β c G*Wplus β c G x*Wminus β c G y := by
  rw [wilson_factor axis]
  unfold W0 Wplus Wminus
  have hb := slabWeight_agree axis .boundary β c (merge G x y) (merge G (fun _=>1) (fun _=>1))
    (fun e h => by
      have hb : linkTag axis e=.boundary := h.elim id id
      simp only [merge_boundary _ _ _ _ hb])
  have hp := slabWeight_agree axis .plus β c (merge G x y) (merge G x (fun _=>1))
    (fun e h => by
      rcases h with h|h
      · simp only [merge_boundary _ _ _ _ h]
      · simp only [merge_plus _ _ _ _ h])
  have hm := slabWeight_agree axis .minus β c (merge G x y) (merge G (fun _=>1) y)
    (fun e h => by
      rcases h with h|h
      · simp only [merge_boundary _ _ _ _ h]
      · simp only [merge_minus _ _ _ _ h])
  rw [hb,hp,hm]

theorem W0_nonneg {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (hc : ∀ g,0≤c g) (G : BField N axis) : 0≤W0 β c G :=
  slabWeight_nonneg axis .boundary β c hc _

theorem Wplus_nonneg {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (hc : ∀ g,0≤c g) (G : BField N axis) (x : PField N axis) : 0≤Wplus β c G x :=
  slabWeight_nonneg axis .plus β c hc _

theorem Wminus_nonneg {N : ℕ+} {axis : Fin 4} (β : ℝ) (c : SU2→ℝ)
    (hc : ∀ g,0≤c g) (G : BField N axis) (y : MField N axis) : 0≤Wminus β c G y :=
  slabWeight_nonneg axis .minus β c hc _

/-- Exact original weighted fine integral. No boundary or half carries a
separate physical partition normalization. -/
theorem integral_weight_split {N : ℕ+} (axis : Fin 4) (β : ℝ) (c : SU2→ℝ)
    (f : GaugeField (N*2)→ℂ)
    (hf : Integrable (fun U=>(wilsonWeight β c U:ℂ)*f U) (gaugeMeasure (N*2))) :
    (∫ U,(wilsonWeight β c U:ℂ)*f U ∂gaugeMeasure (N*2)) =
      ∫ G, ∫ x, ∫ y, (W0 β c G:ℂ)*Wplus β c G x*Wminus β c G y*
        f (merge (axis:=axis) G x y) ∂mHaar N axis ∂pHaar N axis ∂bHaar N axis := by
  rw [integral_boundarySplit axis _ hf]
  simp_rw [weight_merge,Complex.ofReal_mul]

#print axioms boundarySplit_preserving
#print axioms merge_boundary
#print axioms merge_plus
#print axioms merge_minus
#print axioms integral_boundarySplit
#print axioms weight_merge
#print axioms integral_weight_split
end AuxBoundary

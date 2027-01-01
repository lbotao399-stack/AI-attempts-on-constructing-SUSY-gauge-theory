import LatticeDag.Split.WardHalf
import WardInterpolation.Reconstruction

/-!
# The actual ordered AP arrays

The selected indices, order of factors, subtraction at the finite lattice
and the two quantifiers in Tiny are the ones in the upstream definitions.
-/

noncomputable section

open scoped Topology SchwartzMap
open MeasureTheory Filter GoT GoT.Theory LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Ordered

namespace WardInterpolation.Native

variable {P : Programme} (R' : Renormalization P.tr)

/-- The slot can be the first field, or the field after the current.
No permutation of the product is used. -/
def slot (i N : ℕ) (pre : Word Label) (g : Test) (l : Word Label) : Label →ₗ[ℂ] ℂ where
  toFun V := corrAO R' i N (pre ++ (V, g) :: l)
  map_add' V W := by
    unfold corrAO
    rw [← Compact.expect_add _ _ (good_word i N (pre ++ (V, g) :: l))
      (good_word i N (pre ++ (W, g) :: l))]
    congr 1
    funext U
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      fieldAO_add, Pi.add_apply, add_mul, mul_add]
  map_smul' c V := by
    change corrAO R' i N (pre ++ (c • V, g) :: l) = c * corrAO R' i N (pre ++ (V, g) :: l)
    unfold corrAO
    rw [← Compact.expect_smul _ _ c _]
    congr 1
    funext U
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      fieldAO_smul, Pi.smul_apply, smul_mul_assoc, mul_smul_comm]

/-- All selections, smearings, plateaux and separated spectators occur
in one probe type. -/
structure Probe (P : Programme) where
  s : Selection P.R
  g : Test
  F : Test
  l : Word Label
  ok : Plateau g F (tests l)

def reference (g : Test) : Test := by
  classical
  exact if h : ∃ F, Plateau g F [] then h.choose else 0

theorem reference_ok {g F : Test} {l : List Test} (h : Plateau g F l) :
    Plateau g (reference g) [] := by
  classical
  have he : ∃ F, Plateau g F [] := ⟨F, h.nil⟩
  rw [reference, dif_pos he]
  exact he.choose_spec

def observations : Observations Label (Probe P) where
  insert p := LinearMap.pi fun d => slot R' (p.s.p d.1) (p.s.c d.2) [] p.g p.l
  word p d := corrAO R' (p.s.p d.1) (p.s.c d.2) p.l

def shell (s : Selection P.R) (J : Fin 4 → Label) (g F : Test) (l : Word Label) :
    Label →ₗ[ℂ] WardInterpolation.Raw where
  toFun V d := flux R' s J V g F l d.1 d.2
  map_add' V W := by
    funext d
    simp only [Pi.add_apply, flux, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun μ _ =>
      (slot R' (s.p d.1) (s.c d.2) [(J μ, partialT μ F)] g l).map_add V W
  map_smul' c V := by
    funext d
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, flux, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ =>
      (slot R' (s.p d.1) (s.c d.2) [(J μ, partialT μ F)] g l).map_smul c V

def current (J : Fin 4 → Label) : Current Label (Probe P) where
  anchor p := shell R' p.s J p.g (reference p.g) []
  flux p := shell R' p.s J p.g p.F p.l

theorem tiny_iff (f : WardInterpolation.Raw) :
    (Tiny fun i N => f (i, N)) ↔ Tendsto f tailFilter (𝓝 0) := by
  simp only [Tiny, Metric.tendsto_nhds, dist_zero_right, tailFilter, eventually_curry_iff]

set_option maxHeartbeats 1200000 in
/-- The correction is equivalent to the literal leaf, without a common
limiting functional, bounded spectators, or a zero-energy premise. -/
theorem flux_iff (J : Fin 4 → Label) (δ : Module.End ℂ Label) :
    FluxIsVariation P R' J δ ↔
      ∀ V, observe (observations R') (δ V) = correct (observations R') (current R' J) V := by
  constructor
  · intro h V
    funext p
    obtain ⟨c, hc⟩ := h p.s V p.g
    apply read_of_matches (c := c)
    constructor
    · apply (tiny_iff _).mp
      have he := hc (reference p.g) [] (reference_ok p.ok)
      simp only [corrAO_single, corrAO_nil, mul_one, zero_add] at he
      exact he
    · exact (tiny_iff _).mp (hc p.F p.l p.ok)
  · intro h s V g
    refine ⟨scalar (readArray (shell R' s J g (reference g) [] V)), ?_⟩
    intro F l hF
    let p : Probe P := ⟨s, g, F, l, hF⟩
    have e := matches_of_read (observations R') (current R' J) (congrFun (h V) p)
    let c := scalar (readArray ((current R' J).anchor p V))
    let residual := (current R' J).flux p V -
      ((observations R').insert p (δ V) + c • (observations R').word p)
    have hr : Tendsto residual tailFilter (𝓝 0) := e.2
    exact (tiny_iff residual).mpr hr

end WardInterpolation.Native
end

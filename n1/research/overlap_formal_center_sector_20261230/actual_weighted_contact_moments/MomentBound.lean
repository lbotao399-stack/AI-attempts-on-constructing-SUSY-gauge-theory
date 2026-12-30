import MomentPoint
import MomentSpectral

/-! Physical mixed contacts. The same links supply every matrix entry. -/
set_option autoImplicit false
set_option maxRecDepth 6500
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport MeasureTheory Gauge1655 Finset
open scoped Matrix Polynomial
namespace Moment1655

variable {N : Side} (a β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (e : Site N ≃ Fin (N.val^4)) (n : ℕ) (even : N.val = 2*n)
    (ha : 0 < a) (P Z : ℂ[X]) (vac : HaarLaw a β b sym e [] [] (fun _ => 1) Z)
    (k : ℕ)
include even ha vac

theorem polar_one (f g : Profile N) (p q : Fin 6)
    (law : HaarLaw a β b sym e [polarLabel f p] [polarLabel g q] (fun _ => 1) P) :
    ‖P.coeff k‖ ≤ envelope a e f g * ‖Z.coeff k‖ := by
  apply spectral_bound a β b sym e [polarLabel f p] [polarLabel g q] n even ha rfl P Z law vac k
  intro U
  exact (entry_bound a β b sym e _ _ U).trans_eq (polar_cost a β b e f g p q U)

theorem polar_two (f h g j : Profile N) (p v q w : Fin 6)
    (law : HaarLaw a β b sym e [polarLabel f p,polarLabel h v]
      [polarLabel g q,polarLabel j w] (fun _ => 1) P) :
    ‖P.coeff k‖ ≤ (envelope a e f j * envelope a e h g +
      envelope a e f g * envelope a e h j) * ‖Z.coeff k‖ := by
  apply spectral_bound a β b sym e [polarLabel f p,polarLabel h v] [polarLabel g q,polarLabel j w] n even ha rfl P Z law vac k
  intro U
  simpa only [polar_cost] using det_two_bound a β b sym e
    (polarLabel f p) (polarLabel h v) (polarLabel g q) (polarLabel j w) U

omit even ha vac in
theorem local_cont (r s : Tag N) :
    Continuous (localCost a β b e r s) := by
  have t (r : Tag N) (x : Fin (N.val^4)) :
      Continuous (fun U => sizeAt β b e U r x) := by
    by_cases h : r.usePolar = true
    · simp only [sizeAt,h,if_true]
      exact continuous_const
    · simp only [sizeAt,if_neg h]
      exact (continuous_finsetSum _ (fun i _ =>
        (((cloverContinuous β b (e.symm x)).matrix_elem i r.face).comp
          continuous_subtype_val).norm.pow 2)).sqrt
  exact continuous_finsetSum _ fun x _ => continuous_const.mul ((t r x).mul (t s x))

theorem continuous_cost (es os : List (Tag N)) (bal : es.length = os.length)
    (law : HaarLaw a β b sym e es os (fun _ => 1) P)
    (q : supportSet β b → ℝ) (hq : Continuous q)
    (bound : ∀ U, ‖minorAt (experiment a β b sym e) es os U‖ ≤ q U) :
    ‖P.coeff k‖ ≤ ∫ U, q U * weightedCoeff β b (spectralWeight β b e k) U
        ∂supportMeasure β b := by
  haveI : CompactSpace (supportSet β b) :=
    isCompact_iff_compactSpace.mp (isClosed_tsupport _).isCompact
  obtain ⟨D, hD⟩ := (isCompact_range hq).bddAbove
  exact coeff_bounded_majorant a β b sym e es os ha bal P Z law vac k _
    (spectral_nonneg β b sym e n even k) (spectral_id β b sym e n even k)
    q bound hq.measurable D (fun U => hD ⟨U,rfl⟩)

theorem mixed_one (r s : Tag N) (law : HaarLaw a β b sym e [r] [s] (fun _ => 1) P) :
    ‖P.coeff k‖ ≤ ∫ U, localCost a β b e r s U *
      weightedCoeff β b (spectralWeight β b e k) U ∂supportMeasure β b :=
  continuous_cost a β b sym e n even ha P Z vac k [r] [s] rfl law _
    (local_cont a β b e r s) (entry_bound a β b sym e r s)

theorem mixed_two (r t s u : Tag N)
    (law : HaarLaw a β b sym e [r,t] [s,u] (fun _ => 1) P) :
    ‖P.coeff k‖ ≤ ∫ U, (localCost a β b e r u U * localCost a β b e t s U +
      localCost a β b e r s U * localCost a β b e t u U) *
      weightedCoeff β b (spectralWeight β b e k) U ∂supportMeasure β b :=
  continuous_cost a β b sym e n even ha P Z vac k [r,t] [s,u] rfl law _
    (((local_cont a β b e r u).mul (local_cont a β b e t s)).add
      ((local_cont a β b e r s).mul (local_cont a β b e t u)))
    (det_two_bound a β b sym e r t s u)

end Moment1655

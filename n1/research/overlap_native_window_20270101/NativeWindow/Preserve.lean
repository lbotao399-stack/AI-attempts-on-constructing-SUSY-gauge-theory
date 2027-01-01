import NativeWindow.Programme
import LatticeOpen.Scalar

/-! The averaged clause uses the same projection on the finitely supported jet coefficients. The massless identifications and the spatial quarter turns are exact. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

open LatticeOpen Recon.Quarter

theorem massless_data (p : Tendsto m atTop atTop) (a : LatticeOpen.Massless P B o) :
    LatticeOpen.Massless (program P m p) (notes B m) (fields o p) where
  mass := a.mass
  plain := by
    funext i N
    change (P.R.ren i N).comp (window (m i)) = (B.R.ren i N).comp (window (m i))
    rw [a.plain]
  ordered := congrArg (fun R => truncate R m) a.ordered
  scalar := congrArg (scalar m) a.scalar

theorem plane (ρ σ : Fin 4) (d : ℕ) (v : Label) :
    window d (lquarter ρ σ v) = lquarter ρ σ (window d v) := by
  simp only [WeightTurn.window_apply,WeightTurn.rotate_part,map_sum]

theorem quarter (m : ℕ → ℕ) (h : QuarterCovariant R) : QuarterCovariant (truncate R m) := by
  intro ρ σ e v
  funext i N
  change R.ren i N (window (m i) (lquarter ρ σ v)) = _
  rw [plane]
  exact congrArg (fun F : Fam => F i N) (h ρ σ e (window (m i) v))

theorem quarters (m : ℕ → ℕ) {names : FieldNodes.Names} (h : QuarterConditions R names) :
    QuarterConditions (truncate R m) names := ⟨quarter m h.maps,h.current⟩

theorem averaged (a : Rising 6 m) {c} (h : AveragedRenorm X B c) :
    AveragedRenorm (auxiliary X a.2.2) (notes B m) (fun i N v => c i N (window (m i) v)) where
  fields := NativeDelay.truncate_covariant _ h.fields
  notes := NativeDelay.truncate_covariant _ h.notes
  atZero := by
    funext i N
    change (X.R0.ren i N).comp (window (m i)) = (B.R.ren i N).comp (window (m i))
    rw [h.atZero]
  generators := h.generators
  reflection := h.reflection
  scalar := fun i N v f => h.scalar i N (window (m i) v) f
  odd := fun v e i N => h.odd (window (m i) v) (by rw [← window_parity,e,map_neg]) i N
  mirror := by
    intro μ i N v γ
    rw [window_refl,h.mirror]
  centred := centred a.2.2 h.centred
  plus := plus a h.plus

end NativeWindow

#print axioms NativeWindow.massless_data
#print axioms NativeWindow.plane
#print axioms NativeWindow.quarter
#print axioms NativeWindow.quarters
#print axioms NativeWindow.averaged

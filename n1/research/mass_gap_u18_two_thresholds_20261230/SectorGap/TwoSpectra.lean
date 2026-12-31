import IrCoefficient
import IrExtend

/-!
# Opposite matrix coefficients on two different Hilbert spaces

This generalizes LocalCommutant.opposite (IrOpposite in the compact
commutant proof). Only uniqueness of Fourier transforms and the two
cone supports are used. The operators in the two coefficients need
not be unitarily equivalent.
-/

noncomputable section
open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Theory LocalCommutant BorelCalculus

namespace SectorGap.Intertwiner

variable {T S : Theory}

theorem opposed (h : SYM T) (g : SYM S) (a b : T.H) (c d : S.H)
    (e : ∀ x, ⟪a,T.U.trans x b⟫_ℂ = ⟪c,S.U.trans (-x) d⟫_ℂ) (x : E4) :
    ⟪a,T.U.trans x b⟫_ℂ = ⟪a,b⟫_ℂ := by
  choose μ fin supp q using Proof.VectorMeasure Proof.SymbolBound T.H T.U h.spectrum
  choose ν fin' supp' q' using Proof.VectorMeasure Proof.SymbolBound S.H S.U g.spectrum
  have z (y : E4) : B μ (character y) a b = B (reflected ν) (character y) c d := by
    rw [evaluate_character,B_char q,B_char q',e]
  have u := Meas.ext (B_meas fin a b) (B_meas (finite_reflected ν fin') c d) z (bdd x)
  have m := ext_cone μ supp (fun p hp => positive x hp) a b
  have n := ext_cone ν supp' (f := fun p => cut x (-p)) (g := character 0)
    (fun _ hp => negative x hp) c d
  change B μ (cut x) a b = B (reflected ν) (cut x) c d at u
  rw [m,integrate_map ν (bdd x),n,B_char q,B_char q',Move.trans_zero] at u
  have h0 := e 0
  rw [neg_zero,Move.trans_zero,Move.trans_zero] at h0
  exact u.trans h0.symm

open SpacetimeMixing

/-- Membership in the polynomial domain after each translation. -/
def Moving (T : Theory) (v : T.U.smooth) : Prop :=
  ∀ x, T.U.move x v ∈ T.localVectors

theorem moving_vac (h : SYM T) : Moving T T.Ω := by
  intro x
  rw [Move.move_vac h]
  exact omega_mem T

theorem moving_field (h : SYM T) (V : T.L) {f : Test} (hc : HasCompactSupport f)
    {v : T.U.smooth} (hv : Moving T v) : Moving T (T.field V f v) := by
  intro x
  rw [Move.move_field h]
  exact insert_field _ (OddLocal.compact_tr f hc x) (hv x)

theorem moving_word (h : SYM T) {l : List (T.L × Test)} (hc : CompactWord (T := T) l) :
    Moving T (word T l T.Ω) := by
  induction l with
  | nil => exact moving_vac h
  | cons a l ih =>
    exact moving_field h a.1 (hc a (List.mem_cons_self ..))
      (ih fun p hp => hc p (List.mem_cons_of_mem _ hp))

/-- Equality on compact vacuum words determines a continuous function. -/
theorem on_words {E : Type} [TopologicalSpace E] [T2Space E] [AddCommMonoid E] [Module ℂ E]
    (h : SYM T) (L M : T.H →L[ℂ] E)
    (e : ∀ l, CompactWord (T := T) l → L (word T l T.Ω) = M (word T l T.Ω)) :
    L = M := by
  apply ContinuousLinearMap.ext
  have j : (fun x => L x) = (fun x => M x) := by
    refine Continuous.ext_on (LocalCore.total_of_sym h) L.continuous M.continuous ?_
    rintro _ ⟨w,hw,rfl⟩
    change L (w : T.H) = M (w : T.H)
    unfold Theory.localVectors at hw
    induction hw using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨l,c,rfl⟩ := ha
      exact e l c
    | zero => simp
    | add a b _ _ i k => simp only [Submodule.coe_add,map_add,i,k]
    | smul t a _ i => simp only [Submodule.coe_smul,map_smul,i]
  exact congrFun j

end SectorGap.Intertwiner
#print axioms SectorGap.Intertwiner.opposed
#print axioms SectorGap.Intertwiner.on_words

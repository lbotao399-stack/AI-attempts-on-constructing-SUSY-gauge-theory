import SectorGap.Line
import MixSpace
import MixTranslate
import IrDense

/-!
# The vacuum separates even local polynomials on the smooth domain

The time and forward null directions suffice. This is a weak statement
on the common domain. It uses neither an algebra of bounded observables
nor a core assumption on closures of smeared fields.
-/

noncomputable section

open scoped InnerProductSpace ComplexConjugate
open GoT GoT.Deriv Filter Set SpacetimeMixing

namespace SectorGap.Local

variable {T : Theory}

def margin (x : E4) := Real.sqrt (spaceSq x) - |x 0|

def far : Filter E4 := comap margin atTop

def time : E4 := EuclideanSpace.single 0 (1 : ℝ)

def ray : E4 := time + EuclideanSpace.single 1 (1 : ℝ)

theorem from_far (h : SYM T) (a b : T.H)
    (z : ∀ᶠ x in far, ⟪a,T.U.trans x b⟫_ℂ = 0) : ⟪a,b⟫_ℂ = 0 := by
  obtain ⟨s,hs,i⟩ := mem_comap.mp z
  obtain ⟨R,hR⟩ := mem_atTop_sets.mp hs
  have d : ∀ p ∈ forwardCone, 0 ≤ ray 0 * p 0 - ∑ k : Fin 3, ray k.succ * p k.succ := by
    intro p hp
    have b := (le_abs_self _).trans (Band.abs_le_of_cone hp 1)
    simpa [ray,time,Fin.sum_univ_succ,EuclideanSpace.single_apply] using sub_nonneg.mpr b
  have e : ∀ p ∈ forwardCone, 0 ≤ time 0 * p 0 - ∑ k : Fin 3, time k.succ * p k.succ := by
    intro p hp
    simpa [time,Fin.sum_univ_succ,EuclideanSpace.single_apply] using hp.1
  have key (t : ℝ) (k : |t-(R+2)| < 1) : ⟪a,T.U.trans (t • ray) b⟫_ℂ = 0 := by
    have small (u : ℝ) (hu : |u-(-t)| < 1) :
        ⟪a,T.U.trans (u • time) (T.U.trans (t • ray) b)⟫_ℂ = 0 := by
      rw [← T.U.trans_add]
      refine i (hR _ ?_)
      have id : margin (u • time + t • ray) = |t| - |u+t| := by
        simp [margin,spaceSq,Fin.sum_univ_succ,time,ray,EuclideanSpace.single_apply,
          Real.sqrt_sq_eq_abs]
      rw [id]
      rw [sub_neg_eq_add] at hu
      linarith [(abs_lt.mp k).1,le_abs_self t]
    simpa only [zero_smul,Move.trans_zero] using Line.uniqueness h e zero_lt_one small 0
  simpa only [zero_smul,Move.trans_zero] using Line.uniqueness h d zero_lt_one key 0

/-- Pointwise commutation far away in spacelike directions. -/
def Remote {T : Theory} (A : Module.End ℂ T.U.smooth) : Prop :=
  ∀ (V : T.L) (f : Test), HasCompactSupport f →
    ∀ᶠ x in far, Commute A (T.field V (tr x f))

theorem remote_field (h : SYM T) (V : T.L) (hv : T.par V = V)
    (f : Test) (cf : HasCompactSupport f) : Remote (T.field V f) := by
  intro W g cg
  have lim : Tendsto (fun x : E4 => √(spaceSq x) - |x 0|) far atTop := tendsto_comap
  filter_upwards [SpacetimeMixing.separate (X := id) lim g f cg cf] with x hx
  apply h.local_even V W hv
  intro a ha b hb
  have hsq : spaceSq (a-b) = spaceSq (b-a) := by
    simp [spaceSq]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsq,← neg_sub (b 0) (a 0),neg_sq]
  exact hx b hb a ha

theorem remote_comm {A B : Module.End ℂ T.U.smooth} (a : Remote A) (b : Remote B) (c : ℂ) :
    Remote (A * B - B * A - c • 1) := by
  intro W g cg
  filter_upwards [a W g cg,b W g cg] with x ax bx
  exact ((ax.mul_left bx).sub_left (bx.mul_left ax)).sub_left
    (show Commute (c • (1 : Module.End ℂ T.U.smooth)) _ by
      unfold Commute SemiconjBy
      rw [smul_mul_assoc,mul_smul_comm,one_mul,mul_one])

theorem kill_word (h : SYM T) {A : Module.End ℂ T.U.smooth} (a : Remote A)
    (z : A T.Ω = 0) (l : List (T.L × Test)) (cl : CompactWord (T := T) l) :
    ∀ᶠ x in far, A (T.U.move x (word T l T.Ω)) = 0 := by
  induction l with
  | nil => exact .of_forall fun x => by simpa [word,Move.move_vac h] using z
  | cons p l ih =>
    filter_upwards [a p.1 p.2 (cl p (List.mem_cons_self ..)),
      ih (fun q hq => cl q (List.mem_cons_of_mem _ hq))] with x ax bx
    change A (T.U.move x (T.field p.1 p.2 (word T l T.Ω))) = 0
    rw [Move.move_field h]
    change (A * T.field p.1 (tr x p.2)) (T.U.move x (word T l T.Ω)) = 0
    rw [ax.eq,Module.End.mul_apply,bx,map_zero]

theorem separating (h : SYM T) {A B : Module.End ℂ T.U.smooth} (adj : IsAdj A B)
    (a : Remote A) (z : A T.Ω = 0) : A = 0 := by
  have bz (w : T.U.smooth) : (B w : T.H) = 0 := by
    apply LocalCommutant.poly_inner h
    intro P p
    unfold localPoly at p
    induction p using Submodule.span_induction with
    | mem P hp =>
      obtain ⟨l,c,rfl⟩ := hp
      rw [inner_zero_right,← inner_conj_symm]
      suffices ⟪(B w : T.H),(word T l T.Ω : T.H)⟫_ℂ = 0 by rw [this,map_zero]
      apply from_far h
      filter_upwards [kill_word h a z l c] with x hx
      change ⟪(B w : T.H),(T.U.move x (word T l T.Ω) : T.H)⟫_ℂ = 0
      rw [← adj,hx,Submodule.coe_zero,inner_zero_right]
    | zero => simp
    | add p q _ _ i j =>
      simp only [LinearMap.add_apply,Submodule.coe_add,inner_add_left,i,j]
    | smul c p _ i => simp only [LinearMap.smul_apply,Submodule.coe_smul,inner_smul_left,i]
  exact LinearMap.ext fun v => ext_inner_smooth fun w => by rw [adj,bz]; simp

end SectorGap.Local

#print axioms SectorGap.Local.separating

import VfoTurn

/-!
# Use the quarter turn twice to cover the reverse time order
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace VacuumTestsFree

open SmoothProfiles LevelReadings
open Function
open LatticeDag.Split
variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable {U V : Label} {m n : ℕ} {w : Window}
open scoped Matrix
variable {g : SL2 × SL2} {R : E4 ≃ₗᵢ[ℝ] E4}

theorem tilt (b : Built S G o M) (a : Action G o g R) (t : ∀ x, R x 0 = x 1)
    (f : First G V) : First G (o.rot g⁻¹ V) := by
  let y := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![1,1,0,0]
  refine overlap_zero b R R.continuous (map_zero _) (y := y) (show (0:ℝ) < 1 from zero_lt_one)
    (by rw [t]; exact zero_lt_one) ?_
  intro W x hx hy
  have e := a (o.rot g⁻¹ V) W x (pair_injective hx)
  rw [rot_rot,mul_inv_cancel,map_one] at e
  exact e.symm.trans (f _ _ hy)

theorem turn_back (rot : RotationClauses G o) (b : Built S G o M)
    (a : Action G o g R) (t : ∀ x, R x 0 = x 1) (f : First G V) :
    First G (o.rot (-1,1) V) := by
  let v := (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![-1,1,0,0]
  let F : E4 → E4 := fun y => R.symm (-y)
  have fy : 0 < F (R v) 0 := by
    unfold F
    rw [map_neg,R.symm_apply_apply,PiLp.neg_apply]
    change (0:ℝ) < -(-1)
    norm_num
  refine overlap_zero b F (by unfold F; fun_prop) (by simp [F]) (y := R v)
    (by rw [t];exact zero_lt_one) fy ?_
  intro W x hx hy
  have ix : Injective (-x) := fun i j e => pair_injective hx (neg_injective e)
  let q : SL2 × SL2 := (-1,1)
  have z := negative rot V (o.rot q⁻¹ W) (-x) ix
  have n : (fun x : E4 => -x) ∘ (-x) = x := by funext i; simp
  change G 2 _ ![o.rot q V,o.rot q (o.rot q⁻¹ W)] = _ at z
  rw [n,rot_rot,mul_inv_cancel,map_one] at z
  refine z.trans ((pull a V _ (-x) ix).trans ?_)
  exact tilt b a t f _ _ hy

theorem backwards (rot : RotationClauses G o) (b : Built S G o M) (f : First G V)
    (W : Label) (x : Fin 2 → E4) (hx : x 1 0 < x 0 0) : G 2 x ![V,W] = 0 := by
  obtain ⟨g,R,a,t⟩ := turn_exists rot
  have e : Injective x := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hx.ne (congrFun (congrArg (fun p : E4 => (p : Fin 4 → ℝ)) h.symm) 0)).elim
    · exact (hx.ne (congrFun (congrArg (fun p : E4 => (p : Fin 4 → ℝ)) h) 0)).elim
    · rfl
  rw [← negative rot V W x e]
  exact turn_back rot b a t f _ _ (by simpa using neg_lt_neg hx)

#print axioms VacuumTestsFree.tilt
#print axioms VacuumTestsFree.turn_back
#print axioms VacuumTestsFree.backwards
end VacuumTestsFree

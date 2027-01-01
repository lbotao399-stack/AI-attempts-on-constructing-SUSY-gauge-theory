import TargetReconstruction.Twisted.SignedCross

/-! Splitting the signed Wilson heat operator for glued fields with a sign on each half. -/

namespace TargetReconstruction.Step05
open Paper Matrix HeatLinks HeatCross SignedLinks SignedCross
open HeatBlocks hiding past
open scoped ComplexConjugate
noncomputable section
namespace SignedHeatSplit
variable {N : ℕ+} {k : ℕ} (f : Fin 4 → Bool) (c : Bool)
  {U : Fin k → Fin k → F N} {X : Fin k → F N}
  (e : Even N.val) (g : Glued U X) (i j : Fin k)
  {x y : Site N} (hx : past x) (hy : past y)

include e g hx hy

private lemma sameLink (d : Fin 4) (a b : Fin 3) :
    link (Function.update f 3 c) (U i j) d x a y b = link f (X j) d x a y b := by
  rw [link,link,edgeP e g i j hx hy]
  by_cases hd : d=3
  · subst d
    by_cases h : x + unitStep 3 = y
    · simp [(inside e hx hy h).1]
    · simp [edge,h]
  · rw [Function.update_of_ne hd]

private lemma timeLink (a b : Fin 3) :
    link (Function.update f 3 c) (U i j) 3 (R x) a (R y) b = link f (X i) 3 y b x a := by
  rw [link,link,edgeT e g i j hx hy]
  by_cases h : y + unitStep 3 = x
  · simp [(inside e hy hx h).1,(inside e hy hx h).2]
  · simp [edge,h]

private lemma spaceLink {d : Fin 4} (hd : d ≠ 3) (a b : Fin 3) :
    link (Function.update f 3 c) (U i j) d (R x) a (R y) b = link f (X i) d x a y b := by
  rw [link,link,edgeS e g i j hx hy hd,Function.update_of_ne hd,if_neg hd,if_neg hd,
    show R x d = x d by simp [R,mirrorGluinoSite,hd]]

private lemma relOp (a b : Fin 3) :
    HeatSplit.Rel 1 (block (op (Function.update f 3 c) (U i j)) (R x) a (R y) b)
      (block (op f (X i)) x a y b) := by
  rw [blocks,blocks]
  simp only [rr.injective.eq_iff]
  intro s t
  rw [Matrix.add_apply,Matrix.add_apply,map_add,mul_add,Matrix.sum_apply,Matrix.sum_apply,
    map_sum,Finset.mul_sum]
  congr 1
  · split
    · simp only [Matrix.smul_apply,smul_eq_mul,HeatSplit.relI s t,map_mul,map_ofNat]; ring
    · simp
  refine Finset.sum_congr rfl fun d _ => ?_
  have z := HeatSplit.relBand d (real_link f (X i) d x a y b) (real_link f (X i) d y b x a) s t
  by_cases hd : d=3
  · subst d
    rw [timeLink f c e g i j hx hy,timeLink f c e g i j hy hx]
    simpa only [if_true] using z
  · rw [spaceLink f c e g i j hx hy hd,spaceLink f c e g i j hy hx hd]
    simpa only [if_neg hd] using z

omit hx hy in
lemma halves (p q : T (P (N:=N))) :
    let K := kernel (onSpin chargeConj) (op (Function.update f 3 c) (U i j))
    K (pos p) (pos q) = kernel (onSpin chargeConj) (op f (X j)) (pos p) (pos q) ∧
    K (negIdx mirror p) (negIdx mirror q) * -(sign phase p * sign phase q) =
      conj (kernel (onSpin chargeConj) (op f (X i)) (pos p) (pos q)) := by
  rcases p with ⟨⟨⟨x,s,a⟩,hx⟩,l⟩
  rcases q with ⟨⟨⟨y,t,b⟩,hy⟩,r⟩
  dsimp only [negIdx,mirror,sign,phase,pos]
  constructor
  · simp only [entry,blocks,sameLink f c e g i j hx hy,sameLink f c e g i j hy hx]
  · rw [entry,entry]
    exact HeatSplit.relCoeff (relOp f c e g i j hx hy a b)
      (relOp f c e g i j hy hx b a).adj s t l r

end SignedHeatSplit

theorem signedHeatSplit : SignedHeatSplit := by
  intro N θ f k σ U X e h g
  classical
  rw [HeatSplit.half_eq]
  have halves (i j) := SignedHeatSplit.halves f (σ i == σ j) e g i j
  refine HeatBlocks.split (HeatSplit.reflection e h) (onSpin chargeConj)
    (fun i j => op (Function.update f 3 (σ i == σ j)) (U i j))
    (fun i => kernel (onSpin chargeConj) (op f (X i)))
    (fun (z : Subtype (active (N:=N))) i => rowV (σ i) (X i) z)
    (-(∑ _ : Component N, (3:ℂ))/8) ?_
    (fun i j p q => (halves i j p q).1) (fun i j p q => (halves i j p q).2)
    (fun i j => mixedV f (σ i) (σ j) e g i j)
  intro i j
  rw [trace_op _ e]
  simp only [map_div₀,map_neg,map_sum,map_ofNat]
  ring

end
end TargetReconstruction.Step05

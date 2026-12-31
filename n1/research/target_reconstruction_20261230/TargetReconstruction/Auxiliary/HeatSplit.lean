import TargetReconstruction.Statements.AuxiliarySplit
import TargetReconstruction.Auxiliary.HeatCross

namespace TargetReconstruction.Step05
open Paper Matrix HeatLinks HeatCross
open HeatBlocks hiding past
open scoped ComplexConjugate
noncomputable section
namespace HeatSplit
variable {N : ℕ+} {k : ℕ}

lemma flipFlip : Function.Involutive HeatCross.flip := by intro s; fin_cases s <;> rfl
lemma eps_sq (s : Fin 4) : eps s * eps s = 1 := by fin_cases s <;> simp [eps]
lemma real_eps (s : Fin 4) : conj (eps s) = eps s := by fin_cases s <;> simp [eps]

lemma reflection (e : Even N.val) {θ : Grassmann N → Grassmann N} (h : IsMirror θ) :
    Reflection P θ mirror phase := by
  refine ⟨?_,fun p => side e p.1,fun p => eps_sq _,h.add,h.smul,h.one,h.mul,?_⟩
  · rintro ⟨x,s,a⟩; simp [mirror,rr _,flipFlip _]
  · rintro ⟨x,s,a⟩
    change θ (gluino (x,s,a)) = eps s • gluino (R x,HeatCross.flip s,a)
    rw [h.gluino,Fin.sum_univ_four]
    fin_cases s <;> simp [eps,HeatCross.flip,R,chargeConj,gamma,Matrix.mul_apply,Fin.sum_univ_four]

lemma half_eq (N : ℕ+) : halfSites N = half (P (N:=N)) := by
  have eq (x : Site N) :
      ((x 3).valMinAbs < 0 ∨ x 3 = ((N.val/2 : ℕ) : ZMod N.val)) ↔ past x := by
    rw [← not_le,ZMod.valMinAbs_nonneg_iff,cut_iff,past]; omega
  unfold halfSites half
  congr 1
  ext z
  constructor
  · rintro ⟨x,s,a,h,rfl⟩
    exact ⟨(x,s,a),(eq x).mp h,rfl⟩
  · rintro ⟨⟨x,s,a⟩,h,rfl⟩
    exact ⟨x,s,a,(eq x).mpr h,rfl⟩

/-- Spin blocks related by the signed reflection, up to a scalar. -/
def Rel (c : ℂ) (A B : Spin) : Prop :=
  ∀ s t, A (HeatCross.flip s) (HeatCross.flip t) = c * eps s * eps t * conj (B s t)

variable {c d : ℂ} {A B D G : Spin}

lemma Rel.mul (h : Rel c A B) (k : Rel d D G) : Rel (c*d) (A*D) (B*G) := by
  intro s t
  rw [Matrix.mul_apply,Matrix.mul_apply,map_sum,Finset.mul_sum,
    ← Equiv.sum_comp (Function.Involutive.toPerm HeatCross.flip flipFlip)]
  refine Finset.sum_congr rfl fun u _ => ?_
  change A (HeatCross.flip s) (HeatCross.flip u) * D (HeatCross.flip u) (HeatCross.flip t) = _
  rw [h,k,map_mul]
  linear_combination (c * d * eps s * eps t * conj (B s u) * conj (G u t)) * eps_sq u

lemma Rel.adj (h : Rel 1 A B) : Rel 1 Aᴴ Bᴴ := by
  intro s t
  simp only [conjTranspose_apply,h t s,Complex.star_def,map_mul,map_one,real_eps]; ring

lemma Rel.sub (h : Rel c A B) (k : Rel c D G) : Rel c (A-D) (B-G) := by
  intro s t
  rw [Matrix.sub_apply,Matrix.sub_apply,h,k,map_sub,mul_sub]

lemma relC : Rel (-1) chargeConj chargeConj := by
  intro s t; fin_cases s <;> fin_cases t <;> simp [chargeConj,eps,HeatCross.flip]

lemma relI : Rel 1 1 1 := by
  intro s t
  simp only [Matrix.one_apply,flipFlip.injective.eq_iff]
  split_ifs with h
  · subst t; simp [eps_sq]
  · simp

lemma relG (d : Fin 4) : Rel (if d=3 then -1 else 1) (gamma d) (gamma d) := by
  intro s t
  fin_cases d <;> fin_cases s <;> fin_cases t <;> simp [gamma,eps,HeatCross.flip]

lemma real_edge (V : F N) (d x a y b) : conj (edge V d x a y b) = edge V d x a y b := by
  have u (g : SU2) (a b) : conj (adjoint g a b) = adjoint g a b := adjoint_real g a b
  unfold edge cut; split_ifs <;> simp [u]


lemma relBand (d : Fin 4) {u v : ℂ} (hu : conj u = u) (hv : conj v = v) :
    Rel 1 (if d=3 then band d v u else band d u v) (band d u v) := by
  intro s t
  have hg := relG d s t
  by_cases h : d=3 <;> simp only [h,if_true,if_false,band,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,relI s t,map_add,map_sub,map_mul,map_neg,map_div₀,map_one,map_ofNat,hu,hv] at * <;>
    rw [hg] <;> ring

lemma relW {U : Fin k → Fin k → F N} {X : Fin k → F N}
    (e : Even N.val) (g : Glued U X) (i j : Fin k)
    {x y : Site N} (hx : past x) (hy : past y) (a b : Fin 3) :
    Rel 1 (block (W (U i j)) (R x) a (R y) b) (block (W (X i)) x a y b) := by
  rw [wilson_block,wilson_block]
  simp only [rr.injective.eq_iff]
  intro s t
  rw [Matrix.add_apply,Matrix.add_apply,map_add,mul_add,Matrix.sum_apply,Matrix.sum_apply,
    map_sum,Finset.mul_sum]
  congr 1
  · split
    · simp only [Matrix.smul_apply,smul_eq_mul,relI s t,map_mul,map_ofNat]; ring
    · simp
  refine Finset.sum_congr rfl fun d _ => ?_
  have z := relBand d (real_edge (X i) d x a y b) (real_edge (X i) d y b x a) s t
  by_cases h : d=3
  · subst d
    rw [edgeT e g i j hx hy,edgeT e g i j hy hx]
    simpa only [if_true] using z
  · rw [edgeS e g i j hx hy h,edgeS e g i j hy hx h]
    simpa only [if_neg h] using z

lemma relCoeff (h : Rel 1 A B) (k : Rel 1 D G) (s t : Fin 4) (l r : Bool) :
    coeff A D (HeatCross.flip s) (HeatCross.flip t) l r * -(sg (eps s) l * sg (eps t) r) =
      conj (coeff B G s t l r) := by
  have u := relC.mul (h.sub k) s t
  have v := ((relC.mul k).mul relC) s t
  have w := k.mul relC s t
  have f (z : ℂ) : eps s * eps t * z * (eps s * eps t) = z := by
    calc
      _ = eps s * eps s * (eps t * eps t) * z := by ring
      _ = z := by rw [eps_sq,eps_sq,one_mul,one_mul]
  cases l <;> cases r <;> simp only [coeff,sg,if_true,if_false,Bool.false_eq_true,
    u,v,w,map_mul,map_neg,map_div₀,map_ofNat,map_one,map_zero,zero_mul]
  · linear_combination (1/8:ℂ) * f (conj ((chargeConj * (B-G)) s t))
  · linear_combination -(1/2:ℂ) * f (conj ((chargeConj * G * chargeConj) s t))
  · linear_combination -(1/2:ℂ) * f (conj ((G * chargeConj) s t))


lemma ff {U : Fin k → Fin k → F N} {X : Fin k → F N}
    (e : Even N.val) (g : Glued U X) (i j : Fin k) (p q : T (P (N:=N))) :
    kernel (onSpin chargeConj) (W (U i j)) (negIdx mirror p) (negIdx mirror q) *
        -(sign phase p * sign phase q) =
      conj (kernel (onSpin chargeConj) (W (X i)) (pos p) (pos q)) := by
  rcases p with ⟨⟨⟨x,s,a⟩,hx⟩,l⟩
  rcases q with ⟨⟨⟨y,t,b⟩,hy⟩,r⟩
  change past x at hx
  change past y at hy
  dsimp only [negIdx,mirror,sign,phase,pos]
  rw [entry,entry]
  exact relCoeff (relW e g i j hx hy a b) (relW e g i j hy hx b a).adj s t l r

lemma same {U : Fin k → Fin k → F N} {X : Fin k → F N}
    (e : Even N.val) (g : Glued U X) (i j : Fin k) (p q : T (P (N:=N))) :
    kernel (onSpin chargeConj) (W (U i j)) (pos p) (pos q) =
      kernel (onSpin chargeConj) (W (X j)) (pos p) (pos q) := by
  rcases p with ⟨⟨⟨x,s,a⟩,hx⟩,l⟩
  rcases q with ⟨⟨⟨y,t,b⟩,hy⟩,r⟩
  change past x at hx
  change past y at hy
  dsimp only [pos]
  rw [entry,entry,pp e g i j hx hy,pp e g i j hy hx]

end HeatSplit

/-- The moved Wilson heat operator splits into two drifts and the two planes of rows. -/
theorem heatSplit : HeatSplit := by
  intro N θ k U X e h g
  classical
  rw [HeatSplit.half_eq]
  refine HeatBlocks.split (HeatSplit.reflection e h) (onSpin chargeConj) (fun i j => W (U i j))
    (fun i => kernel (onSpin chargeConj) (W (X i)))
    (fun (d : Subtype (active (N:=N))) i => v (X i) d)
    (-(∑ _ : Component N, (3:ℂ))/8) ?_ (HeatSplit.same e g) (HeatSplit.ff e g) (mixed e g)
  intro i j
  rw [trace_W e]
  simp only [map_div₀,map_neg,map_sum,map_ofNat]
  ring


end
end TargetReconstruction.Step05


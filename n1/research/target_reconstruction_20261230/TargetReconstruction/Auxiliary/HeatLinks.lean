import TargetReconstruction.Auxiliary.HeatBlocks
import TargetReconstruction.Auxiliary.Symmetries
import Paper.Transport
import Paper.Wilson

namespace TargetReconstruction.Step05.HeatLinks
open Paper Matrix
open scoped ComplexConjugate
noncomputable section
set_option linter.unusedSectionVars false
variable {N : ℕ+} {k : ℕ}

abbrev Site := Paper.Lattice
abbrev F (N : ℕ+) := GaugeField (N*2)
abbrev Spin := Matrix (Fin 4) (Fin 4) ℂ
abbrev R (x : Site N) := mirrorGluinoSite x
def past (x : Site N) : Prop := N.val/2 ≤ (x 3).val
def cut (t : ZMod N.val) : ℂ := if t = ((N.val/2 : ℕ) : ZMod N.val) then -1 else 1

def W (U : F N) : FieldOp N := onSpin gammaFive * movedWilson (fermionLinks U)

def block (A : FieldOp N) (x : Site N) (a : Fin 3) (y : Site N) (b : Fin 3) : Spin :=
  of fun s t => A (x,s,a) (y,t,b)

lemma left (S : Spin) (A : FieldOp N) (x a y b) :
    block (onSpin S * A) x a y b = S * block A x a y b := by
  ext s t; exact spin_left S A x s a _

lemma right (S : Spin) (A : FieldOp N) (x a y b) :
    block (A * onSpin S) x a y b = block A x a y b * S := by
  ext s t; exact spin_right S A y t b _

lemma adj (A : FieldOp N) (x a y b) :
    block (star A) x a y b = (block A y b x a)ᴴ := rfl

def edge (U : F N) (d : Fin 4) (x : Site N) (a : Fin 3) (y : Site N) (b : Fin 3) : ℂ :=
  if x + unitStep d = y then
    (if d = 3 then cut (y 3) else cut (x d)) * adjoint (fermionLinks U (x,d)) a b
  else 0

def band (d : Fin 4) (u v : ℂ) : Spin :=
  (-(1/2:ℂ)*(u+v)) • (1 : Spin) + ((1/2:ℂ)*(u-v)) • gamma d

lemma moved (U : F N) :
    W U = rowSign N * wilson (seam N) (fermionLinks U) * rowSign N := by
  unfold W movedWilson hermitianWilson
  simp only [mul_assoc]
  rw [← mul_assoc (onSpin gammaFive) (rowSign N), Symmetries.spin_rowSign, mul_assoc,
    ← mul_assoc (onSpin gammaFive) (onSpin gammaFive), spin_mul, five_sq, spin_one, one_mul]

lemma cut_sq (z : ZMod N.val) : cut z * cut z = 1 := by unfold cut; split <;> simp

/-- Forward and reverse entries, with the sign moved to the incoming temporal edge. -/
lemma hop (U : F N) (d : Fin 4) (x : Site N) (s a) (y : Site N) (t b) :
    cut (x 3) * hopping (seam N) (fermionLinks U) d (x,s,a) (y,t,b) * cut (y 3) =
      edge U d x a y b * (1 : Spin) s t := by
  simp only [hopping,of_apply,edge,seam]
  by_cases e : x + unitStep d = y
  · subst y
    rw [if_pos rfl,if_pos rfl]
    change cut _ * (cut (x d) * _) * _ = _
    by_cases h : d = 3
    · subst d; rw [if_pos rfl,← mul_assoc,cut_sq,one_mul]; ring
    · rw [if_neg h,show (x + unitStep d : Site N) 3 = x 3 by simp [unitStep,Ne.symm h]]
      linear_combination (cut (x d) * ((1 : Spin) s t * adjoint (fermionLinks U (x,d)) a b)) * cut_sq (x 3)
  · simp [e]

lemma back (U : F N) (d : Fin 4) (x : Site N) (s a) (y : Site N) (t b) :
    cut (x 3) * star (hopping (seam N) (fermionLinks U) d) (x,s,a) (y,t,b) * cut (y 3) =
      edge U d y b x a * (1 : Spin) s t := by
  rw [← hop_transpose,transpose_apply,mul_comm _ (cut _),← mul_assoc, mul_comm (cut (y 3)) (cut (x 3))]
  simpa [mul_comm,mul_left_comm,mul_assoc,Matrix.one_apply,eq_comm] using hop U d y t b x s a

lemma diag (x : Site N) (s a) (y : Site N) (t b) :
    cut (x 3) * (1 : FieldOp N) (x,s,a) (y,t,b) * cut (y 3) =
      if x=y ∧ a=b then (1 : Spin) s t else 0 := by
  by_cases e : x=y
  · subst y; by_cases r : a=b <;> by_cases u : s=t <;> simp [Matrix.one_apply,r,u,cut_sq]
  · simp [e]

lemma gh (U : F N) (d : Fin 4) (x : Site N) (s a) (y : Site N) (t b) :
    cut (x 3) * (onSpin (gamma d) * ((1/2:ℝ) •
      (hopping (seam N) (fermionLinks U) d - star (hopping (seam N) (fermionLinks U) d))) : FieldOp N)
        (x,s,a) (y,t,b) * cut (y 3) =
      (1/2:ℂ) * (edge U d x a y b - edge U d y b x a) * gamma d s t := by
  rw [spin_left,Finset.mul_sum,Finset.sum_mul]
  trans ∑ u, (1/2:ℂ) * (edge U d x a y b - edge U d y b x a) * gamma d s u * (1 : Spin) u t
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul,Complex.ofReal_div,
      Complex.ofReal_one,Complex.ofReal_ofNat]
    linear_combination (gamma d s u / 2) * hop U d x u a y t b -
      (gamma d s u / 2) * back U d x u a y t b
  · simp [Matrix.one_apply]

set_option maxHeartbeats 800000 in
lemma wilson_block (U : F N) (x : Site N) (a) (y : Site N) (b) :
    block (W U) x a y b = (if x=y ∧ a=b then (3:ℂ) • (1 : Spin) else 0) +
      ∑ d, band d (edge U d x a y b) (edge U d y b x a) := by
  apply Matrix.ext
  intro s t
  rw [block,of_apply,moved,rowSign,mul_diagonal,diagonal_mul]
  change cut (x 3) * wilson _ _ _ _ * cut (y 3) = _
  let D := if x=y ∧ a=b then (1 : Spin) s t else 0
  have hd : (if x=y ∧ a=b then (3:ℂ) • (1 : Spin) else 0) s t = -D + ∑ _ : Fin 4, D := by
    unfold D; split <;> simp; ring
  simp only [wilson,Matrix.add_apply,Matrix.neg_apply,Matrix.sum_apply,mul_add,add_mul,
    Finset.mul_sum,Finset.sum_mul,mul_neg,neg_mul,diag,gh,hd,← Finset.sum_add_distrib,add_assoc]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun d _ => ?_)
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,Complex.real_smul,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,band,smul_eq_mul,D]
  linear_combination diag x s a y t b - (1/2:ℂ) * hop U d x s a y t b -
    (1/2:ℂ) * back U d x s a y t b


lemma size (e : Even N.val) : 1 < N.val := by have := N.pos; obtain ⟨_,_⟩ := e; omega

lemma trace_W (e : Even N.val) (U : F N) :
    trace (W U) = ∑ _ : Component N, (3:ℂ) := by
  refine Finset.sum_congr rfl fun ⟨x,s,a⟩ _ => ?_
  change block (W U) x a x a s s = _
  have hn (d : Fin 4) : x + unitStep d ≠ x := by
    intro u
    have z := congrFun (add_eq_left.mp u) d
    simp only [unitStep,Pi.single_eq_same,Pi.zero_apply] at z
    have := congrArg ZMod.val z
    rw [ZMod.val_one'' (by have := size e; omega),ZMod.val_zero] at this
    contradiction
  simp [wilson_block,edge,hn,band]

lemma rr : Function.Involutive (R (N:=N)) := by
  intro x; funext d
  by_cases u : d = 3
  · subst d; simp [R,mirrorGluinoSite]
  · simp [R,mirrorGluinoSite,u]

lemma rt (x : Site N) : (R x 3).val = N.val - 1 - (x 3).val := by
  have l := (x 3).val_lt
  have a : R x 3 = ((N.val - ((x 3).val+1) : ℕ) : ZMod N.val) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val]
    simp [R,mirrorGluinoSite]; ring
  rw [a,ZMod.val_natCast_of_lt (by omega)]; omega

lemma side (e : Even N.val) (x : Site N) : past (R x) ↔ ¬ past x := by
  unfold past; rw [rt]; obtain ⟨_,_⟩ := e; have := (x 3).val_lt; omega

lemma spatial {d : Fin 4} (hd : d ≠ 3) (x : Site N) :
    R (x + unitStep d) = R x + unitStep d := by
  funext r; by_cases hr : r=3
  · subst r; simp [R,mirrorGluinoSite,unitStep,Ne.symm hd]
  · simp [R,mirrorGluinoSite,hr]

lemma temporal (x : Site N) : R (x + unitStep 3) + unitStep 3 = R x := by
  funext r; by_cases hr : r=3
  · subst r; simp [R,mirrorGluinoSite,unitStep]; ring
  · simp [R,mirrorGluinoSite,hr,unitStep]

lemma stepval (e : Even N.val) (x : Site N) :
    ((x + unitStep 3 : Site N) 3).val =
      if (x 3).val+1=N.val then 0 else (x 3).val+1 := by
  have := size e
  simp only [Pi.add_apply,unitStep,Pi.single_eq_same,ZMod.val_add,ZMod.val_one'' (by omega : N.val ≠ 1)]
  split_ifs with h
  · rw [h,Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by have := (x 3).val_lt; omega)]

lemma cut_iff (x : Site N) :
    x 3 = ((N.val/2 : ℕ) : ZMod N.val) ↔ (x 3).val=N.val/2 := by
  rw [← (ZMod.val_injective N.val).eq_iff,ZMod.val_natCast_of_lt (by have := N.pos; omega)]

lemma inside (e : Even N.val) {x y : Site N} (hx : past x) (hy : past y)
    (h : x + unitStep 3 = y) : cut (y 3) = 1 ∧ cut (R x 3) = 1 := by
  have u := stepval e x
  rw [h] at u
  have := size e
  unfold past at *
  simp only [cut,cut_iff,rt]
  obtain ⟨_,_⟩ := e
  split_ifs at * <;> first | exact ⟨rfl,rfl⟩ | omega

lemma fineR (x : Site N) : mirrorSite (fineSite x) = fineSite (R x) := by
  funext d
  by_cases hd : d=3
  · subst d
    simp only [mirrorSite,Function.update_self,fineSite,rt]
    rw [neg_eq_iff_add_eq_zero,← Nat.cast_add,
      show 2*(x 3).val+1+(2*(N.val-1-(x 3).val)+1) = (N*2 : ℕ+).val by
        change _ = N.val*2; have := (x 3).val_lt; omega,ZMod.natCast_self]
  · simp [mirrorSite,hd,fineSite,R,mirrorGluinoSite]

lemma mirrorSpace {d : Fin 4} (hd : d ≠ 3) (x : Site N) :
    mirrorSite (x + unitStep d) = mirrorSite x + unitStep d := by
  funext r; by_cases hr : r=3
  · subst r; simp [mirrorSite,unitStep,Ne.symm hd]
  · simp [mirrorSite,hr]

lemma mirrorTime (x : Site N) : mirrorSite (x + unitStep 3) = mirrorSite x - unitStep 3 := by
  funext r; by_cases hr : r=3
  · subst r; simp [mirrorSite,unitStep]; ring
  · simp [mirrorSite,hr,unitStep]

lemma finePast {x : Site (N*2)} (h : N.val ≤ (x 3).val) (d : Fin 4) : PastLink (N:=N) (x,d) := by
  have u : (x 3).valMinAbs < 0 ∨ x 3 = (N.val : ZMod (N*2 : ℕ+).val) := by
    rw [← not_le,ZMod.valMinAbs_nonneg_iff,← (ZMod.val_injective _).eq_iff,
      ZMod.val_natCast_of_lt (by change N.val < N.val*2; have := N.pos; omega)]
    change ¬ (x 3).val ≤ N.val*2/2 ∨ _
    omega
  unfold PastLink; split
  · exact u
  · exact u.imp_left le_of_lt

lemma fineVal (e : Even N.val) {x : Site N} (hx : past x) :
    N.val < (fineSite x 3).val := by
  unfold past at hx
  unfold fineSite
  rw [ZMod.val_natCast_of_lt (by change _ < N.val*2; have := (x 3).val_lt; omega)]
  obtain ⟨_,_⟩ := e; omega

lemma outPast (e : Even N.val) {x : Site N} (hx : past x) (d : Fin 4) :
    PastLink (N:=N) (fineSite x,d) := finePast (fineVal e hx).le d

lemma inPast (e : Even N.val) {x : Site N} (hx : past x) (d : Fin 4) :
    PastLink (N:=N) (fineSite x - unitStep d,d) := by
  apply finePast
  have u := fineVal e hx
  by_cases h : d=3
  · subst d
    have t : (1:ZMod (N*2 : ℕ+).val).val = 1 :=
      ZMod.val_one'' (by change N.val*2 ≠ 1; have := N.pos; omega)
    simp only [Pi.sub_apply,unitStep,Pi.single_eq_same]
    rw [ZMod.val_sub (by omega),t]; omega
  · rw [Pi.sub_apply,unitStep,Pi.single_eq_of_ne (Ne.symm h),sub_zero]; exact u.le

lemma second {x y : Site N} {d : Fin 4} (h : x + unitStep d = y) :
    fineSite x + unitStep d = fineSite y - unitStep d := by
  rw [eq_sub_iff_add_eq,← site_twice,h]


lemma inv_adj (g : SU2) (a b : Fin 3) : adjoint g⁻¹ a b = adjoint g b a := by
  have u : adjoint g⁻¹ = star (adjoint g) := congrArg Subtype.val (map_inv adjointHom g)
  rw [u,Matrix.star_apply,adjoint_real]

variable {U : Fin k → Fin k → F N} {X : Fin k → F N}
  (e : Even N.val) (g : Glued U X) (i j : Fin k)
  {x y : Site N} (hx : past x) (hy : past y)

include e g hx hy
lemma edgeP (d : Fin 4) (a b : Fin 3) :
    edge (U i j) d x a y b = edge (X j) d x a y b := by
  unfold edge
  by_cases u : x + unitStep d = y
  · rw [if_pos u,if_pos u,fermionLinks,fermionLinks,second u,
      (g i j _ (outPast e hx d)).1,(g i j _ (inPast e hy d)).1]
  · rw [if_neg u,if_neg u]

lemma edgeS {d : Fin 4} (hd : d ≠ 3) (a b : Fin 3) :
    edge (U i j) d (R x) a (R y) b = edge (X i) d x a y b := by
  have eq : R x + unitStep d = R y ↔ x + unitStep d = y := by
    rw [← spatial hd,rr.injective.eq_iff]
  have et : R x d = x d := by simp [R,mirrorGluinoSite,hd]
  simp only [edge,eq,if_neg hd,et]
  split_ifs with u
  · have v := (g i j _ (outPast e hx d)).2
    have w := (g i j _ (inPast e hy d)).2
    rw [← second u] at w
    simp only [mirrorLinks,if_neg hd,mirrorSpace hd,fineR] at v w
    rw [fermionLinks,fermionLinks,v,w]
  · rfl

lemma edgeT (a b : Fin 3) :
    edge (U i j) 3 (R x) a (R y) b = edge (X i) 3 y b x a := by
  have eq : R x + unitStep 3 = R y ↔ y + unitStep 3 = x := by
    constructor
    · intro u; have t := temporal (R x)
      rw [u,rr y,rr x] at t; exact t
    · intro u; rw [← u,temporal]
  simp only [edge,eq,if_true]
  split_ifs with u
  · have v := (g i j _ (outPast e hy 3)).2
    have w := (g i j _ (inPast e hx 3)).2
    simp only [mirrorLinks,if_true,sub_add_cancel,mirrorTime,fineR] at v w
    have t : R x + unitStep 3 = R y := eq.mpr u
    rw [(inside e hy hx u).1,(inside e hy hx u).2,fermionLinks,fermionLinks,
      second t,second u,← v,← w,← _root_.mul_inv_rev,inv_adj]
  · rfl

lemma pp (a b : Fin 3) : block (W (U i j)) x a y b = block (W (X j)) x a y b := by
  simp only [wilson_block,edgeP e g i j hx hy,edgeP e g i j hy hx]


omit g in
lemma mid (h : R x + unitStep 3 = y) :
    x = y ∧ cut (y 3) = -1 := by
  have u := stepval e (R x)
  rw [h,rt] at u
  have := size e
  have l := (x 3).val_lt
  unfold past at *
  obtain ⟨_,_⟩ := e
  split_ifs at u
  · omega
  constructor
  · funext d
    by_cases hd : d=3
    · subst d; apply ZMod.val_injective; omega
    · rw [← h]; simp [R,mirrorGluinoSite,hd,unitStep]
  · rw [cut,if_pos ((cut_iff y).mpr (by omega))]

omit g in
lemma wrap (h : y + unitStep 3 = R x) : x = y ∧ cut (R x 3) = 1 := by
  have u := stepval e y
  rw [h,rt] at u
  have := size e
  have l := (x 3).val_lt
  unfold past at *
  obtain ⟨_,_⟩ := e
  split_ifs at u
  · constructor
    · funext d
      by_cases hd : d=3
      · subst d; apply ZMod.val_injective; omega
      · have v := congrFun h d
        simpa [R,mirrorGluinoSite,hd,unitStep] using v.symm
    · rw [cut,if_neg (by rw [cut_iff,rt]; omega)]
  · omega

def color (V : F N) (x : Site N) (w : Bool) (c a : Fin 3) : ℂ :=
  if w then
    if x + unitStep 3 = R x then adjoint (V (fineSite x,3)) a c else 0
  else if R x + unitStep 3 = x then adjoint (V (fineSite x - unitStep 3,3)) c a else 0

omit e g hx hy in
lemma real_color (V : F N) (x : Site N) (w : Bool) (c a : Fin 3) :
    conj (color V x w c a) = color V x w c a := by
  unfold color; split_ifs <;> first | exact adjoint_real .. | exact map_zero _

def pair (A B : F N) (x : Site N) (a : Fin 3) (y : Site N) (b : Fin 3) (w : Bool) : ℂ :=
  if x=y then ∑ c, color A x w c a * color B y w c b else 0

/-- Midplane factorization with the incoming half-link, as in MidpointColorBinding. -/
lemma edge_mid (a b : Fin 3) :
    edge (U i j) 3 (R x) a y b = -pair (X i) (X j) x a y b false := by
  by_cases q : x=y
  · subst y
    simp only [edge,if_true,pair,color,Bool.false_eq_true,if_false]
    by_cases h : R x + unitStep 3 = x
    · have u := (g i j _ (inPast e hx 3)).2
      simp only [mirrorLinks,if_true,sub_add_cancel,fineR] at u
      rw [if_pos h,(mid e hx hx h).2,fermionLinks,second h,(g i j _ (inPast e hx 3)).1,
        ← inv_inv (U i j _),u,adjoint_mul,Matrix.mul_apply]
      simp [h,inv_adj]
    · simp [h]
  · have hn : R x + unitStep 3 ≠ y := fun h => q (mid e hx hy h).1
    simp [edge,hn,pair,q]

/-- Wrap factorization with the outgoing half-link. -/
lemma edge_wrap (a b : Fin 3) :
    edge (U i j) 3 y b (R x) a = pair (X i) (X j) x a y b true := by
  by_cases q : x=y
  · subst y
    simp only [edge,if_true,pair,color]
    by_cases h : x + unitStep 3 = R x
    · have u := (g i j _ (outPast e hx 3)).2
      simp only [mirrorLinks,if_true,mirrorTime,fineR] at u
      rw [if_pos h,(wrap e hx hx h).2,one_mul,fermionLinks,second h,(g i j _ (outPast e hx 3)).1,
        ← inv_inv (U i j _),u,adjoint_mul,Matrix.mul_apply]
      simp [h,inv_adj,mul_comm]
    · simp [h]
  · have hn : y + unitStep 3 ≠ R x := fun h => q (wrap e hx hy h).1
    simp [edge,hn,pair,q]


omit g in
lemma noSpace {d : Fin 4} (hd : d ≠ 3) (V : F N) (a b : Fin 3) :
    edge V d (R x) a y b = 0 ∧ edge V d y b (R x) a = 0 := by
  have hn : R x 3 ≠ y 3 := fun h => (side e x).mp (by unfold past; rw [h]; exact hy) hx
  have l : R x + unitStep d ≠ y := by
    intro u; exact hn (by simpa [unitStep,Ne.symm hd] using congrFun u 3)
  have r : y + unitStep d ≠ R x := by
    intro u; exact hn (by simpa [unitStep,Ne.symm hd] using (congrFun u 3).symm)
  simp [edge,l,r]

/-- The two directed mixed blocks retain both temporal terms at period two. -/
lemma crossing (a b : Fin 3) :
    let z := pair (X i) (X j) x a y b
    block (W (U i j)) (R x) a y b = band 3 (-z false) (z true) ∧
    block (W (U i j)) y b (R x) a = band 3 (z true) (-z false) := by
  have n : R x ≠ y := fun h => (side e x).mp (h.symm ▸ hy) hx
  simp only [wilson_block,n,Ne.symm n,false_and,if_false,zero_add]
  constructor
  · rw [Finset.sum_eq_single 3,edge_mid e g i j hx hy,edge_wrap e g i j hx hy]
    · intro d _ hd
      rw [(noSpace e hx hy hd _ _ _).1,(noSpace e hx hy hd _ _ _).2]
      simp [band]
    · simp
  · rw [Finset.sum_eq_single 3,edge_mid e g i j hx hy,edge_wrap e g i j hx hy]
    · intro d _ hd
      rw [(noSpace e hx hy hd _ _ _).1,(noSpace e hx hy hd _ _ _).2]
      simp [band]
    · simp

example (a b : Fin 3) :
    let z := pair (X i) (X j) x a y b
    block (W (U i j)) (R x) a y b = band 3 (-z false) (z true) ∧
    block (W (U i j)) y b (R x) a = band 3 (z true) (-z false) :=
  crossing e g i j hx hy a b

end
end TargetReconstruction.Step05.HeatLinks

import YM.Lattice.Subdivision
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Isolated exact arithmetic spine of author Cascade.Eel (21–28) and May (33–52).
Namespace split avoids changing or claiming replay of the full author modules.
Same actual Side and Ratio; no matter price hypotheses introduced. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Cascade.IsolatedScalar432
open YM.Lattice Finset
open scoped BigOperators
lemma side_pos (n : Side) : (0:ℝ)<(n.val:ℝ) := by exact_mod_cast n.property
variable {n f : Side}
abbrev Natht(v: Side):= (v.val:ℝ)
abbrev Taper(v:Side):=Real.sqrt (Natht v)
def spiceM:ℝ:=8/(12*Real.pi^2)
lemma log_l(G:Ratio n f): Real.log f.val=Real.log n.val+Real.log G.count.val:=by rw [G.exact_size,Nat.cast_mul,Real.log_mul (side_pos n).ne' (side_pos G.count).ne']
lemma pineN (x: Side): 0<Taper x ∧1≤Taper x ∧ Taper x*Taper x=Natht x∧Real.log x.val ≤ 2*Taper x∧0≤Real.log x.val:=by
 have hx:0<(x.val:ℝ):=side_pos _; let t:= Taper x; have hp: t*t=Natht x:=Real.mul_self_sqrt hx.le; have he:0<t:=Real.sqrt_pos.mpr hx; have h:1≤Natht x:=by exact_mod_cast x.property
 refine ⟨he,?_,hp,?_,Real.log_nonneg h⟩; change 1≤t; nlinarith
 rw [show (x.val:ℝ)=_ from hp.symm, Real.log_mul he.ne' he.ne']; linarith only [Real.log_le_self he.le]
lemma growT (n f:Side)(G: Ratio n f): Taper f=Taper n*Taper G.count:=by unfold Taper Natht; rw [G.exact_size,Nat.cast_mul]; exact Real.sqrt_mul (by positivity) _
lemma localG(F:ℕ→Side)(P A:ℕ→ℝ)(l C B:ℝ)(L:Side)
    (hh:0≤B)(t:4≤L.val)(k:ℕ)(h: ∀ i, i<k → ∃ g:Ratio (F i) (F (i+1)),g.count=L)(e:∀ i, i≤k → |P i-l*Real.log (F i).val|≤ C)
    (y:∀ i, i<k → |P i+A i-P (i+1)|≤ B/Taper (F i)) :
    |(∑ i∈range k,A i)-k*(l*Real.log L.val)|≤2*B+C+C:=by
 let d(i):=P i+A i-P (i+1)
 have hx(i)(g:i<k): B/Taper (F i)≤ 2*B*( (Taper (F i))⁻¹ - (Taper (F (i+1)))⁻¹):=by
    obtain ⟨G,p⟩:= h i g; rw [growT _ _ G,p]; obtain ⟨r,v,w,-,-⟩:=pineN L; have he : 2 ≤ Taper L:=by nlinarith only [r,w,(show 4≤Natht L by exact_mod_cast t)]; done
    let u:= Taper (F i); have hu:= pineN (F i); have hy:0<u:=hu.1; change _≤ 2*B*(u⁻¹- (u*Taper L)⁻¹); have ht:(u*Taper L)⁻¹ ≤ (u*2)⁻¹:= inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left he hy.le); apply le_trans (le_of_eq (show B/u= 2*B*(u⁻¹ - (u*2)⁻¹) by field_simp; ring)); gcongr
 have ht (n:ℕ)(g:n≤k):|(∑ i∈range n,d i)|≤2*B*( (Taper (F 0))⁻¹-(Taper (F n))⁻¹):=by
    induction n with
    | zero=>simp
    | succ n ih=> rw [sum_range_succ]; refine (abs_add_le ..).trans ((add_le_add (ih (by omega)) ((y n (by omega)).trans (hx _ (by omega)))).trans_eq (by ring))
 have hy(n:ℕ)(g:n≤k): (∑ i∈ range n,d i)=P 0+(∑ i∈range n,A i)-P n∧Real.log (F n).val = Real.log (F 0).val +n*Real.log L.val:=by
   induction n with
   | zero=> simp
   | succ n ih=> obtain ⟨ht,hx⟩:= ih (by omega); obtain ⟨G,p⟩:= h n (by omega); rw [log_l G,p,hx]; rw [sum_range_succ,sum_range_succ,ht]; refine ⟨?_,?_⟩; unfold d; abel; push_cast; ring
 obtain ⟨hp,h⟩:= hy k le_rfl; have hu:|(∑ i∈range k,d i)|≤2*B:= by
    apply (ht k le_rfl).trans; apply mul_le_of_le_one_right (by positivity); exact (sub_le_self _ (inv_nonneg.mpr (pineN (F k)).1.le)).trans (inv_le_one_of_one_le₀ (pineN (F 0)).2.1)
 rw [show (∑ i∈ range k,A i)- k*(l*Real.log L.val)=(∑ i∈range k,d i)-(P 0-l*Real.log (F 0).val)+(P k-l*Real.log (F k).val) by rw [hp,h]; push_cast; ring]; exact (abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans (add_le_add hu (e _ (Nat.zero_le _)))) (e _ le_rfl))

theorem actualAuthorSpicePhysical432 : -spiceM/4 = -(4/3:ℝ)/(8*Real.pi^2) := by
  unfold spiceM
  field_simp [Real.pi_ne_zero]
  <;> ring

end YM.CF.Cascade.IsolatedScalar432
#print axioms YM.CF.Cascade.IsolatedScalar432.localG
#print axioms YM.CF.Cascade.IsolatedScalar432.actualAuthorSpicePhysical432

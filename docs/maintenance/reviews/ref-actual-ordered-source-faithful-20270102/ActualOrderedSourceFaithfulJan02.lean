import Cutoff.Native
import YM.CF.Fock.Snow

/-! Source candidate against #3125. This proves vector separation, not
merely equality of paired Pfaffians. Not yet elaborated in the full port. -/
noncomputable section
namespace Paper.CutComparison
open Matrix Finset YM.CF YM.CF.Fock YM.CF.Pastry YM.CF.Reed
open YM.CF.Dial YM.CF.Scree YM.CF.Spire YM.CF.Tulip
open scoped Matrix.Norms.L2Operator InnerProductSpace BigOperators
attribute [local instance] YM.CF.opCStarAlgebra

variable {n : Type*} [LinearOrder n] [Fintype n]

private def rowSign (s : Finset n) (i : n) : ℂ := if i∈s then 1 else -1

private lemma rowSign_ne (s : Finset n) (i : n) : rowSign s i ≠ 0 := by
  unfold rowSign
  split <;> norm_num

private lemma adjThink (s : Finset n) (i : n) :
    star ((think s).term i) = rowSign s i • twist (flake s) (put i) := by
  rw [flake_put]
  by_cases h : i∈s
  · simp [think,rowSign,drift,h,takeF]
  · simp [think,rowSign,drift,h,takeF]

private lemma adjThinkWord (s : Finset n) (w : List n) :
    star ((w.reverse.map (think s).term).prod) =
      (w.map (rowSign s)).prod • twist (flake s) ((w.map put).prod) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.prod_append,List.prod_cons,List.prod_nil,mul_one,star_mul]
    rw [adjThink s i,ih,map_mul,Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]

private lemma rowWord_ne (s : Finset n) (w : List n) :
    (w.map (rowSign s)).prod ≠ 0 := by
  induction w with
  | nil => simp
  | cons i w ih => exact mul_ne_zero (rowSign_ne s i) ih

private lemma adjNativeWord (s t : Finset n) :
    ∃ c : ℂ, c ≠ 0 ∧
      acts (star (nativePoly (think s) (((t.sort (·≤·)).reverse.map gen).prod)))
        (basisKet s) =
        c • acts (flake s).val (basisKet t) := by
  let w := t.sort (·≤·)
  refine ⟨(w.map (rowSign s)).prod,rowWord_ne s w,?_⟩
  rw [native_word,wordF,adjThinkWord,act_smul]
  congr 1
  change acts (twist (flake s) (poke t)) (basisKet s) = _
  rw [← flake_vac s,← swivel,poked]

private lemma mateBasis (N : YM.Lattice.Side) :
    ∃ c : ℂ, c ≠ 0 ∧ mateK N = c • basisKet (Tset N) := by
  let b := Tset N
  let v := mateK N
  let t := basisKet b
  let c := inner ℂ t v
  have hs : Sea (cutM b) v := (touchP N) ▸ tickB N
  have hx : v = c • t := by
    nth_rw 1 [←hs.1]
    rw [cutLine,cut_oneAct]
    unfold t c
    rw [basis_inner]
  refine ⟨c,?_,hx⟩
  intro h
  have ht := hs.2
  rw [hx,h,zero_smul,norm_zero] at ht
  norm_num at ht

/-- The actual native old ordered source separates every full Fock vector.
No occupied-rank equality, no inverse overlap, no normalized mark quotient. -/
theorem orderedSource_separatesJan02 {N : YM.Lattice.Side} (k : Lattice N)
    (v : Phys N) (h : ∀ x : Grassmann N, beamZ N (acts (orderedAction k x) v)=0) :
    v=0 := by
  have hn (x : Grassmann N) : beamZ N (acts (nativeSource k x) v)=0 :=
    (native_inverse k x v).trans (h _)
  have ht (x : Grass (Single N)) :
      beamZ N (acts (nativePoly (think (Tset N)) x) v)=0 := by
    let y := subst ((nativeRows k)ᴴ) x
    have hy : subst (nativeRows k) y=x := by
      unfold y
      rw [subst_comp,(nativeRows_unit k).2,subst_one]
    have he := hn y
    rw [nativeSource,AlgHom.comp_apply,hy] at he
    exact he
  obtain ⟨c,hc,hm⟩ := mateBasis N
  let u := flake (Tset N)
  have hrows (t : Finset (Single N)) :
      inner ℂ (acts u.val (basisKet t)) v=0 := by
    obtain ⟨d,hd,hdv⟩ := adjNativeWord (Tset N) t
    have e := ht (((t.sort (·≤·)).reverse.map gen).prod)
    rw [beamZ,← act_inner,hm,map_smul,hdv,smul_smul,inner_smul_left] at e
    exact (mul_eq_zero.mp e).resolve_left (star_ne_zero.mpr (mul_ne_zero hc hd))
  have h0 : acts (star u.val) v = 0 := by
    apply PiLp.ext
    intro t
    rw [← basis_inner,PiLp.zero_apply,← act_inner,star_star]
    exact hrows t
  nth_rw 1 [← act_starUnit u v]
  rw [h0,map_zero]
end Paper.CutComparison
end

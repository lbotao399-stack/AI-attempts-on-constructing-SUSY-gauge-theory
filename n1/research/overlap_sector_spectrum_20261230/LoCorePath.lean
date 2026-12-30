import LoAllTests
import LoDualBoost
import LoSmooth

/-!
# A local family of Euclidean words satisfies every translated scalar test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzFirst LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {w : W} {D : Set W} {v q : T.H} {G : ℝ → T.H} {δ : ℝ}

theorem initial (m : Motions P) (f : Functional P K) (d : Core P D) (j : w ∈ D)
    (a : HasDerivAt (fun s : ℝ => T.U.lor (boost s) v) q 0) (y : ℝ) :
    HasDerivAt (fun s => ⟪T.U.lor (boost y) v,P.val (P.turn s w)⟫_ℂ)
      (-Complex.I * ⟪T.U.lor (boost y) q,P.val w⟫_ℂ) 0 := by
  have e := LorentzScalar.all m f d j (T.U.lor (boost y) v)
  have r := (dual a (P.val w) y).const_mul Complex.I
  simpa only [discrepancy,inner_sub_right,inner_smul_right,sub_add_cancel,zero_add,mul_neg,
    neg_mul] using e.add r

theorem path (m : Motions P) (f : Functional P K) (d : Core P D)
    (r : ∀ t : ℝ, |t| < δ → P.turn t w ∈ D ∧ G t = P.val (P.turn t w)) :
    Pairings T G δ := by
  refine ⟨_,regular_dense T,?_⟩
  intro v hv
  obtain ⟨q,a⟩ := hv
  refine ⟨q,a,?_⟩
  intro y t ht
  obtain ⟨i,j⟩ := r t ht
  have e : HasDerivAt (fun s => ⟪T.U.lor (boost y) v,P.val (P.turn s (P.turn t w))⟫_ℂ)
      (-Complex.I * ⟪T.U.lor (boost y) q,P.val (P.turn t w)⟫_ℂ) (t-t) := by
    rw [sub_self]
    exact initial m f d i a y
  have b := e.scomp (h := fun x : ℝ => x-t) t ((hasDerivAt_id' t).sub_const t)
  rw [one_smul] at b
  rw [j]
  apply b.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const ht] with s hs
  dsimp only [Function.comp_apply]
  rw [(r s hs).2,m.turn_add,sub_add_cancel]

#print axioms LorentzScalar.initial
#print axioms LorentzScalar.path
end LorentzScalar

import SectorGap.ContactPair

/-!
# Optional gluino slots in a cubic observable

A curvature supplies the scalar slot. A covariant derivative can change
the color but its support leaves the site. Two such changes in a single
triple would cost at least thirteen units of weight.
-/

noncomputable section
open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeDag.Ordered LatticeDag.Exchange
namespace SectorGap.LocalOrder

variable {n : ℕ}

def atom : Option (Slot n) → Obs n
  | none => 1
  | some i => FreeAlgebra.ι ℂ i

def compatible (i j : Option (Slot n)) : Prop :=
  ∀ a b, i = some a → j = some b → contact a b = 0

theorem compatible_iff {i j : Slot n} :
    compatible (some i) (some j) ↔ contact i j = 0 := by
  constructor
  · exact fun h => h i j rfl rfl
  rintro h a b ha hb
  cases ha
  cases hb
  exact h

variable [NeZero n]

theorem three (i j k : Slot n) (a : contact i j = 0)
    (b : contact i k = 0) (c : contact j k = 0) :
    order (FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k)) =
      FreeAlgebra.ι ℂ i * (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ k) := by
  simpa [mon_cons,mon_nil,orderWord,Fin.sum_univ_two,Fin.sum_univ_one,a,b,c]
    using monomial [i,j,k]

theorem compatible_three (i j k : Option (Slot n))
    (a : compatible i j) (b : compatible i k) (c : compatible j k) :
    order (atom i * (atom j * atom k)) = atom i * (atom j * atom k) := by
  rcases i with _|i <;> rcases j with _|j <;> rcases k with _|k <;>
    simp only [compatible_iff,atom,
      one_mul,mul_one,empty,letter,pair] at *
  · simp [c]
  · simp [b]
  · simp [a]
  · exact three i j k a b c

def parts (U : Config n) (x : Site n) : Factor → Option (Slot n) → ℂ
  | (.curv ds μ ν,a),none =>
    ds.foldr (colorDiff U) (fun y b =>
      (XuGap.ActualMicroscopicRowsU01.curvatureCoord U y μ ν b : ℂ)) x a
  | (.gluino ds α,a),some i => spinDiffs U ds (x,α,a) i
  | _,_ => 0

theorem expand_factor (U : Config n) (x : Site n) (p : Factor) :
    factorAt U x p = ∑ i, parts U x p i • atom i := by
  rcases p with ⟨(_|_),a⟩ <;>
    simp [factorAt,Fintype.sum_option,parts,atom,Algebra.algebraMap_eq_smul_one,row]

theorem support (hn : 2 ≤ n) (U : Config n) (x : Site n) (p : Factor) (i : Slot n)
    (h : parts U x p (some i) ≠ 0) (hp : p.1.weight ≤ 6) :
    (i.1 = x ∧ i.2.2 = p.2) ∨ (i.1 ≠ x ∧ 5 ≤ p.1.weight) := by
  rcases p with ⟨(⟨ds,μ,ν⟩ | ⟨ds,α⟩),a⟩
  · exact (h rfl).elim
  rcases ds with _|⟨μ,_|⟨ν,l⟩⟩
  · have e : (x,α,a) = i := by
      by_contra k
      exact h (by simp [parts,spinDiffs,Matrix.one_apply,k])
    subst i
    exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨fun e => h (derivative hn U μ (x,α,a) i e),le_rfl⟩
  simp only [Letter.weight,List.length_cons] at hp
  omega

theorem distinct (hn : 2 ≤ n) (U : Config n) (x : Site n)
    {p q : Factor} (hp : p.1.weight ≤ 6) (hq : q.1.weight ≤ 6)
    (w : p.1.weight + q.1.weight ≤ 9) (e : p.2 ≠ q.2)
    {i j : Option (Slot n)} (hi : parts U x p i ≠ 0) (hj : parts U x q j ≠ 0) :
    compatible i j := by
  rintro a b rfl rfl
  by_cases d : a.1 = b.1
  · have k : a.2.2 ≠ b.2.2 := by
      intro z
      rcases support hn U x p a hi hp with h|h <;>
        rcases support hn U x q b hj hq with l|l
      · exact e (h.2.symm.trans (z.trans l.2))
      · exact l.1 (d.symm.trans h.1)
      · exact h.1 (d.trans l.1)
      · omega
    simp [contact,charge,liftSpin,k]
  exact apart a b d

end SectorGap.LocalOrder

#print axioms SectorGap.LocalOrder.compatible_iff
#print axioms SectorGap.LocalOrder.three
#print axioms SectorGap.LocalOrder.compatible_three
#print axioms SectorGap.LocalOrder.expand_factor
#print axioms SectorGap.LocalOrder.support
#print axioms SectorGap.LocalOrder.distinct

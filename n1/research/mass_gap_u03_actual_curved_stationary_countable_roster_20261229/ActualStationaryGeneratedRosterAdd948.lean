import XuGap.ActualStationaryGeneratedRoster948

/-! Literal addition/subtraction of distinct original ordered rosters.
The lower-output subtraction never discards or identifies terms. -/
noncomputable section
namespace XuGap.ActualStationaryGeneratedRosterAdd948
open scoped Matrix BigOperators
open XuGap.ActualStationaryCountableMarkedEval948 XuGap.ActualStationaryGeneratedRoster948
variable {X M L R:Type*}

def addFamily {k:ℕ} (A:Family X M L k) (B:Family X M R k) : Family X M (L⊕R) k where
  coefficient x y:=Sum.elim (A.coefficient x y) (B.coefficient x y)
  marks x y:=Sum.elim (A.marks x y) (B.marks x y)
  degree x y t:=by cases t with | inl l=>exact A.degree x y l | inr r=>exact B.degree x y r

def negFamily {k:ℕ} (A:Family X M L k) : Family X M L k where
  coefficient x y l:= -A.coefficient x y l
  marks:=A.marks
  degree:=A.degree

theorem add_read {k:ℕ} (A:Family X M L k) (B:Family X M R k) (u:M→ℂ)
    (ha:A.absRead u) (hb:B.absRead u) :
    (addFamily A B).absRead u ∧ (addFamily A B).read u=A.read u+B.read u := by
  have hn (x y:X) :
      Summable (fun t:L⊕R=>‖eval u ((addFamily A B).coefficient x y t) ((addFamily A B).marks x y t)‖) := by
    let g : L⊕R→ℝ := fun t=>‖eval u ((addFamily A B).coefficient x y t) ((addFamily A B).marks x y t)‖
    change Summable g
    have hL : Summable (g ∘ Sum.inl) := ha x y
    have hR : Summable (g ∘ Sum.inr) := hb x y
    exact Summable.sum g hL hR
  refine ⟨hn,?_⟩
  ext x y
  let g : L⊕R→ℂ := fun t=>eval u ((addFamily A B).coefficient x y t) ((addFamily A B).marks x y t)
  change ∑' t,g t = (∑' l,g (Sum.inl l))+(∑' r,g (Sum.inr r))
  have hL : Summable (g ∘ Sum.inl) := (ha x y).of_norm
  have hR : Summable (g ∘ Sum.inr) := (hb x y).of_norm
  exact Summable.tsum_sum hL hR

theorem neg_read {k:ℕ} (A:Family X M L k) (u:M→ℂ) (ha:A.absRead u) :
    (negFamily A).absRead u ∧ (negFamily A).read u=-A.read u := by
  constructor
  · intro x y
    simpa [negFamily,eval] using ha x y
  · ext x y
    simp [Family.read,negFamily,eval,tsum_neg]

end XuGap.ActualStationaryGeneratedRosterAdd948
end
#print axioms XuGap.ActualStationaryGeneratedRosterAdd948.add_read
#print axioms XuGap.ActualStationaryGeneratedRosterAdd948.neg_read

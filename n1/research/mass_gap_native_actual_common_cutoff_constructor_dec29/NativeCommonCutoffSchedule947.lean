import XuGap.NativeCommonPlateau947
namespace XuGap.NativeCommonResidue947
noncomputable section

variable (D:ℕ→Prop) (k entry exitDelay bound:ℕ→ℕ) (hk:∀j,0<k j)

def chosenAdvance (j:ℕ) (S:PlateauState D (k j)):
    PlateauAdvance D (k j) (k (j+1)) S (entry j) (exitDelay j) (bound (j+1)):=
  Classical.choice (advance_exists D (k j) (k (j+1)) (hk (j+1)) S
    (entry j) (exitDelay j) (bound (j+1)))

def states (S0:PlateauState D (k 0)):(j:ℕ)→PlateauState D (k j)
  | 0=>S0
  | j+1=>(chosenAdvance D k entry exitDelay bound hk j (states S0 j)).next

def chosenCutoff (S0:PlateauState D (k 0)) (j:ℕ):ℕ:=
  (chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)).cutoff

theorem states_succ (S0:PlateauState D (k 0)) (j:ℕ):
    states D k entry exitDelay bound hk S0 (j+1)=
      (chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)).next:=by rfl

/-- Every selected cutoff belongs to the same original depth set.
No new bare regulator has been fitted in choosing these cutoffs. -/
theorem cutoff_original (S0:PlateauState D (k 0)) (j:ℕ):
    D (chosenCutoff D k entry exitDelay bound hk S0 j):=
  (states D k entry exitDelay bound hk S0 j).original _
    (chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)).cutoff_retained

theorem cutoff_strict (S0:PlateauState D (k 0)):
    StrictMono (chosenCutoff D k entry exitDelay bound hk S0):=by
  apply strictMono_nat_of_lt_succ
  intro j
  let P:=chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)
  let Q:=chosenAdvance D k entry exitDelay bound hk (j+1) (states D k entry exitDelay bound hk S0 (j+1))
  have h1:=P.next_after
  have h2:=Q.cutoff_inside
  change P.cutoff<Q.cutoff
  have he:P.next.start=(states D k entry exitDelay bound hk S0 (j+1)).start:=rfl
  rw [←he] at h2
  omega

/-- The exact whole-step mesh identity on each selected plateau. -/
theorem cutoff_whole_steps (S0:PlateauState D (k 0)) (j:ℕ):
    ∃m:ℕ,chosenCutoff D k entry exitDelay bound hk S0 j=
      (states D k entry exitDelay bound hk S0 j).start+k j*m:=
  (chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)).cutoff_steps

theorem next_whole_steps (S0:PlateauState D (k 0)) (j:ℕ):
    ∃m:ℕ,(states D k entry exitDelay bound hk S0 (j+1)).start=
      (states D k entry exitDelay bound hk S0 j).start+k j*m:=
  (chosenAdvance D k entry exitDelay bound hk j (states D k entry exitDelay bound hk S0 j)).next_steps

/-- Literal common bare parameters: choosing the cutoff merely
evaluates the original spacing and coefficient at that depth. -/
theorem same_bare_read {E F:Type*} (a:ℕ→E) (β:ℕ→F)
    (S0:PlateauState D (k 0)) (j m:ℕ)
    (hm:chosenCutoff D k entry exitDelay bound hk S0 j=
      (states D k entry exitDelay bound hk S0 j).start+k j*m):
    (a ((states D k entry exitDelay bound hk S0 j).start+k j*m),
       β ((states D k entry exitDelay bound hk S0 j).start+k j*m))=
    (a (chosenCutoff D k entry exitDelay bound hk S0 j),
       β (chosenCutoff D k entry exitDelay bound hk S0 j)):=by rw [←hm]

end
end XuGap.NativeCommonResidue947
#print axioms XuGap.NativeCommonResidue947.states_succ
#print axioms XuGap.NativeCommonResidue947.cutoff_original
#print axioms XuGap.NativeCommonResidue947.cutoff_strict
#print axioms XuGap.NativeCommonResidue947.cutoff_whole_steps
#print axioms XuGap.NativeCommonResidue947.next_whole_steps
#print axioms XuGap.NativeCommonResidue947.same_bare_read


import XuGap.NativeCommonResidue947
namespace XuGap.NativeCommonResidue947
noncomputable section

/-- The retained set is a literal subset of the original selected
depths, all above one current starting residue. -/
structure PlateauState (D:ℕ→Prop) (k:ℕ) where
  start:ℕ
  retained:ℕ→Prop
  unbounded:Unbounded retained
  original:∀d,retained d→D d
  after_start:∀d,retained d→start<d
  same_residue:∀d,retained d→d%k=start%k

/-- One genuine plateau advance. Entrance/final recovery and
next coarser-end requirements are arbitrary finite lower bounds,
chosen in the original order. -/
structure PlateauAdvance (D:ℕ→Prop) (k l:ℕ) (S:PlateauState D k)
    (entrance exitDelay nextBound:ℕ) where
  cutoff:ℕ
  next:PlateauState D l
  cutoff_retained:S.retained cutoff
  cutoff_entrance:entrance≤cutoff
  cutoff_inside:S.start<cutoff
  next_retained:S.retained next.start
  next_after:cutoff+exitDelay+1≤next.start
  next_bound:nextBound≤next.start
  cutoff_steps:∃m:ℕ,cutoff=S.start+k*m
  next_steps:∃m:ℕ,next.start=S.start+k*m
  nested:∀d,next.retained d→S.retained d

/-- Select the actual original cutoff, then a compatible
unbounded subresidue and a sufficiently distant next start. -/
theorem advance_exists (D:ℕ→Prop) (k l:ℕ) (hl:0<l)
    (S:PlateauState D k) (entrance exitDelay nextBound:ℕ):
    Nonempty (PlateauAdvance D k l S entrance exitDelay nextBound):=by
  classical
  obtain ⟨d,hd,hD⟩:=S.unbounded (max entrance (S.start+1))
  have hds:S.start<d:=S.after_start d hD
  have hde:entrance≤d:=(le_max_left _ _).trans hd
  obtain ⟨r,hr⟩:=recurring_residue (tail S.retained d)
    (tail_unbounded S.retained S.unbounded d) l hl
  obtain ⟨b,hb,hR⟩:=hr (max (d+exitDelay+1) nextBound)
  have hSb:S.retained b:=hR.1.1
  let T:PlateauState D l:=
    {start:=b
     retained:=tail (residue (tail S.retained d) l r.val) b
     unbounded:=tail_unbounded _ hr b
     original:=fun n hn=>S.original n hn.1.1.1
     after_start:=fun n hn=>hn.2
     same_residue:=fun n hn=>hn.1.2.trans hR.2.symm}
  refine ⟨⟨d,T,hD,hde,hds,hSb,?_,?_,?_,?_,?_⟩⟩
  · exact (le_max_left _ _).trans hb
  · exact (le_max_right _ _).trans hb
  · exact whole_steps k S.start d hds.le (S.same_residue d hD)
  · exact whole_steps k S.start b (S.after_start b hSb).le (S.same_residue b hSb)
  · intro n hn
    exact hn.1.1.1

/-- Establish the initial state on an arbitrarily large original
depth in the first recurring residue. -/
theorem initial_exists (D:ℕ→Prop) (hD:Unbounded D) (k:ℕ) (hk:0<k)
    (initialBound:ℕ):
    ∃S:PlateauState D k,initialBound≤S.start:=by
  classical
  obtain ⟨r,hr⟩:=recurring_residue D hD k hk
  obtain ⟨b,hb,hRb⟩:=hr initialBound
  let S:PlateauState D k:=
    { start:=b
      retained:=tail (residue D k r.val) b
      unbounded:=tail_unbounded _ hr b
      original:=fun n hn=>hn.1.1
      after_start:=fun n hn=>hn.2
      same_residue:=fun n hn=>hn.1.2.trans hRb.2.symm }
  exact ⟨S,hb⟩

end
end XuGap.NativeCommonResidue947
#print axioms XuGap.NativeCommonResidue947.advance_exists
#print axioms XuGap.NativeCommonResidue947.initial_exists


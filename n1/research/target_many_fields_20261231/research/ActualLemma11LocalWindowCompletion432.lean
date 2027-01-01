import ActualLemma11UsedComponentGaussian432

/-! Original §11.1 local completion invariance. A full active set may
differ outside an actual component's windows, and a row touching a
window may use offsets determined outside the patch. Preserve ALL R
rows, their full offset dependencies in complete support, and derive
identical principal Gram/source/columns, hence covariance/mean. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.MagneticGrid
open Matrix
open scoped BigOperators

variable {I G R : Type}[DecidableEq G][Fintype R]

/-- One literal window bank and physical rows from two outside
completions. Require equal local projections/rows only where the
actual window uses them; global A/f/active may change. -/
theorem actualWindowSamePatchCompletion
    (loc:I↪G)(patch:I→Finset G)(active active':Finset G)
    (hc:∀i,loc i∈patch i)(hl:∀i,loc i∈active)(hl':∀i,loc i∈active')
    (A A':Rows G R)
    (hActive:∀i x,x∈patch i→(x∈active↔x∈active'))
    (hLinear:∀i r x,x∈patch i→x∈active→A.L r x=A'.L r x)
    (hOffset:∀i r x,x∈patch i→x∈active→A.L r x≠0→A.f r=A'.f r):
    let w:Windows I G:=⟨loc,active,patch,hc,hl⟩
    let w':Windows I G:=⟨loc,active',patch,hc,hl'⟩
    w.cov A=w'.cov A' ∧ w.mean A=w'.mean A':=by
  classical
  intro w w'
  have hCoeff:∀i r x,x∈patch i→w.coeff A r x=w'.coeff A' r x:=by
    intro i r x hx
    by_cases ha:x∈active
    · have ha':x∈active':=(hActive i x hx).mp ha
      simp [Windows.coeff,w,w',ha,ha',hLinear i r x hx ha]
    · have ha':x∉active':=fun h=>ha ((hActive i x hx).mpr h)
      simp [Windows.coeff,w,w',ha,ha']
  have hGram:∀i,w.gram A i=w'.gram A' i:=by
    intro i
    ext x y
    simp only [Windows.gram,Matrix.of_apply]
    rw [Finset.sum_congr rfl (fun r _=>by rw [hCoeff i r x.1 x.2,hCoeff i r y.1 y.2])]
    have hx:(x:G)∈active↔(x:G)∈active':=hActive i x.1 x.2
    simp [w,w',hx]
  have hSource:∀i,w.source A i=w'.source A' i:=by
    intro i
    funext x
    unfold Windows.source
    apply Finset.sum_congr rfl
    intro r _
    rw [←hCoeff i r x.1 x.2]
    by_cases hz:w.coeff A r x.1=0
    · simp [hz]
    · have ha:x.1∈active:=by
        by_contra h
        exact hz (by simp [Windows.coeff,w,h])
      have hn:A.L r x.1≠0:=by simpa [Windows.coeff,w,ha] using hz
      rw [hOffset i r x.1 x.2 ha hn]
  have hCol:∀i,w.col A i=w'.col A' i:=by
    intro i
    unfold Windows.col
    rw [hGram i]
    rfl
  have hEntry:∀i x,w.entry A i x=w'.entry A' i x:=by
    intro i x
    by_cases hx:x∈patch i
    · have hw:x∈w.patch i:=hx
      have hw':x∈w'.patch i:=hx
      simp only [Windows.entry,dif_pos hw,dif_pos hw']
      exact congrFun (hCol i) ⟨x,hx⟩
    · have hw:x∉w.patch i:=hx
      have hw':x∉w'.patch i:=hx
      simp only [Windows.entry,dif_neg hw,dif_neg hw']
  constructor
  · ext i j
    simp only [Windows.cov,Matrix.of_apply]
    rw [hEntry i (loc j),hEntry j (loc i)]
  · funext i
    unfold Windows.mean; rw [hCol i, hSource i]

/-- Physical local completion theorem on actual selected used fibers:
the caller obtains patch/loc equality and active-mask equality from
the original complete seed/window/row support table. Offsets from a
row touching the patch are retained in full, not restricted to x. -/
theorem actualWindowCompletion
    (w w':Windows I G)(A A':Rows G R)
    (hLoc:w.loc=w'.loc)(hPatch:w.patch=w'.patch)
    (hActive:∀i x,x∈w.patch i→(x∈w.active↔x∈w'.active))
    (hLinear:∀i r x,x∈w.patch i→x∈w.active→A.L r x=A'.L r x)
    (hOffset:∀i r x,x∈w.patch i→x∈w.active→A.L r x≠0→A.f r=A'.f r):
    w.cov A=w'.cov A'∧w.mean A=w'.mean A':=by
  rcases w with ⟨loc,active,patch,hc,hl⟩
  rcases w' with ⟨loc',active',patch',hc',hl'⟩
  dsimp at hLoc hPatch hActive hLinear hOffset
  subst loc'
  subst patch'
  exact actualWindowSamePatchCompletion loc patch active active' hc hl hl'
    A A' hActive hLinear hOffset

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualWindowCompletion

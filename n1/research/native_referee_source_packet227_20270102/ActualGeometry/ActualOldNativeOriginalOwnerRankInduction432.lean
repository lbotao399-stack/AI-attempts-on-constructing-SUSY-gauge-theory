
import ActualOldNativeGraphAlignedFineReadCore432
import Mathlib.Tactic
namespace XuGap.ActualRepairReferenceSchedule851
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualRepairReferenceCell851
noncomputable section
variable {n:ℕ}[NeZero n] {Cell:Type}
variable (C:CellComplex (n:=n) (Cell:=Cell))
variable (rank:Cell → ℕ)(owner:Site n → Cell)(vert:Cell → Set (Site n))
variable (V:Config n)

/-- Below the actual midpoint-owning cell every physical endpoint
belongs to that cell's vertex closure and its owner has no larger rank. -/
def actualOwnerCompatible432 (g:Frames n Cell)(c:Cell):Prop:=
  ∀ x∈vert c,g c x=g (owner x) x

/-- Assemble from actual vertex owners; no free global physical frame
or equality across two unrelated repair inputs. -/
def actualAssembledOwnerFrame432 (g:Frames n Cell):Site n → SU2:=
  fun x=>g (owner x) x

theorem actualLowerAssembledFit432 (g:Frames n Cell)(c:Cell)(B:ℝ)
    (hMid:∀ e∈C.closure c,C.owns e≠c → rank (C.owns e)<rank c)
    (hEnd:∀ d e,e∈C.closure d → e.1∈vert d ∧ advance e.1 e.2∈vert d)
    (hFit:∀ d,rank d<rank c → fit C V d (g d) B)
    (hAgree:∀ d,rank d<rank c → actualOwnerCompatible432 owner vert g d):
    boundaryFit C V c (actualAssembledOwnerFrame432 owner g) B:=by
  intro e he hne
  let d:=C.owns e
  have hd:rank d<rank c:=hMid e he hne
  have hro:=hEnd d e (C.ownedMem e)
  have hf:=hFit d hd e (C.ownedMem e)
  have hx:=hAgree d hd e.1 hro.1
  have hy:=hAgree d hd (advance e.1 e.2) hro.2
  unfold actualAssembledOwnerFrame432
  rw [←hx,←hy]
  exact hf

/-- Exact finite dimension induction. On each rank simultaneously
adjust the already existing true full-fit frame on its actual closure.
Only ranks 0,…,3 are adjusted; the current rank4 cell receives a boundary
fit, not a continuous three-dimensional boundary extension. The local
adjustment premise is the exact geometric mesh receiver, not a fitted
new field. -/
theorem actualLowerAdjustedFrames432 (R B:ℕ → ℝ)
    (hMono:∀ k,B k≤B (k+1))
    (hRank:∀ c x,x∈vert c → rank (owner x)≤rank c)
    (hStrict:∀ c x,x∈vert c → owner x≠c → rank (owner x)<rank c)
    (hMid:∀ c e,e∈C.closure c → C.owns e≠c → rank (C.owns e)<rank c)
    (hEnd:∀ c e,e∈C.closure c → e.1∈vert c ∧ advance e.1 e.2∈vert c)
    (hTop:ℕ)(hTop4:hTop≤4)
    (hPrior:∀ c,rank c<hTop → ∃g,fit C V c g (R (rank c)))
    (hAdjust:∀ k<hTop,∀ c,rank c=k → ∀ f H:Site n → SU2,
      fit C V c f (R k) → boundaryFit C V c H (B k) → 
      ∃g:Site n → SU2,fit C V c g (B (k+1))∧
      ∀ x∈vert c,owner x≠c → g x=H x):
    ∃g:Frames n Cell,∀ c,rank c<hTop → fit C V c (g c) (B hTop)∧
        actualOwnerCompatible432 owner vert g c:=by
  classical
  have aux:∀ k≤hTop,∃g:Frames n Cell,∀ c,rank c<k → fit C V c (g c) (B k)∧
        actualOwnerCompatible432 owner vert g c:=by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ _=>1,fun c hc=>by omega⟩
    | succ k ih =>
      intro hk
      obtain ⟨g,hg⟩:=ih (by omega)
      have hNew:∀ c,rank c=k → ∃f:Site n → SU2,
          fit C V c f (B (k+1))∧
          ∀ x∈vert c,owner x≠c → f x=actualAssembledOwnerFrame432 owner g x:=by
        intro c hc
        obtain ⟨f,hf⟩:=hPrior c (by omega)
        have hBnd:boundaryFit C V c (actualAssembledOwnerFrame432 owner g) (B k):=
          actualLowerAssembledFit432 C rank owner vert V g c (B k)
            (hMid c) hEnd (fun d hd=>(hg d (by omega)).1)
            (fun d hd=>(hg d (by omega)).2)
        exact hAdjust k (by omega) c hc f _ (by simpa [hc] using hf) hBnd
      let g':Frames n Cell:=fun c=>if hc:rank c=k then Classical.choose (hNew c hc) else g c
      refine ⟨g',?_⟩
      intro c hc
      by_cases hEq:rank c=k
      · have hn:=Classical.choose_spec (hNew c hEq)
        constructor
        · simpa [g',hEq] using hn.1
        · intro x hx
          by_cases ho:owner x=c
          · rw [ho]
          · have hoR:rank (owner x)≤k:=by simpa [hEq] using hRank c x hx
            have hoLt:rank (owner x)<k:=by simpa [hEq] using hStrict c x hx ho
            have hb:=hn.2 x hx ho
            change g' c x=g' (owner x) x
            have hcEq:g' c=Classical.choose (hNew c hEq):=dif_pos hEq
            have hoEq:g' (owner x)=g (owner x):=dif_neg (ne_of_lt hoLt)
            rw [hcEq,hoEq]
            exact hb
      · have hlt:rank c<k:=by omega
        obtain ⟨hf,hagree⟩:=hg c hlt
        constructor
        · intro e he
          exact (by simpa [g',hEq] using hf e he : chord (g' c e.1 * V e * (g' c (advance e.1 e.2))⁻¹)≤B k).trans (hMono k)
        · intro x hx
          have hlt':rank (owner x)<k:=(hRank c x hx).trans_lt hlt
          simpa [g',hEq,ne_of_lt hlt'] using hagree x hx
  exact aux hTop le_rfl

end
end XuGap.ActualRepairReferenceSchedule851

#print axioms XuGap.ActualRepairReferenceSchedule851.actualLowerAssembledFit432
#print axioms XuGap.ActualRepairReferenceSchedule851.actualLowerAdjustedFrames432

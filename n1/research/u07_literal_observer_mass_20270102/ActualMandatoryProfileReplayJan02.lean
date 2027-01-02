import ActualOldOwnerProfileFactors432

/-! Exact original five profile-key equations. No resampling or
normalizing a zero branch; actual selected Sf/Sn, covered and active
are fixed by the same original class. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowPriceBinding851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{F B C K:Type}
  [Fintype F][Fintype B][Fintype C][Fintype K][DecidableEq F][DecidableEq B]
variable (X X':Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
  (covered bad bad':Site n→Bool)(active:Link n→Bool)(rlink rlink':Link n→ℝ)
local notation "Kp" => ActualOldOwnerProfileKey432 F B n

theorem actualMandatoryProfileReplayJan02(p:Kp)
    (ht:X.t=X'.t)
    (hf:∀f,p=.inl f→X.fineGroup f=X'.fineGroup f)
    (hn:∀b,p=.inr (.inl b)→X.noiseGroup b=X'.noiseGroup b)
    (hbad:∀x,p=.inr (.inr (.inl x))→covered x=false→bad x=bad' x)
    (hchart:∀e,p=.inr (.inr (.inr (.inl e)))→active e=true→rlink e=rlink' e)
    (hhaar:∀e,p=.inr (.inr (.inr (.inr e)))→active e=true→rlink e=rlink' e):
    actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active rlink p=
      actualOldOwnerProfileValue432 X' χ rho δ W cchart Sf Sn covered bad' active rlink' p:=by
  classical
  rcases p with p|b|x|e|e
  · simp only [actualOldOwnerProfileValue432,ht,hf p rfl]
  · simp only [actualOldOwnerProfileValue432,ht,hn b rfl]
  · cases h:covered x
    · simp only [actualOldOwnerProfileValue432,h,Bool.false_eq_true,if_false,hbad x rfl h]
    · simp only [actualOldOwnerProfileValue432,h,if_true]
  · cases h:active e
    · simp only [actualOldOwnerProfileValue432,h,Bool.false_eq_true,if_false]
    · simp only [actualOldOwnerProfileValue432,h,if_true,ht,hchart e rfl h]
  · cases h:active e
    · simp only [actualOldOwnerProfileValue432,h,Bool.false_eq_true,if_false]
    · simp only [actualOldOwnerProfileValue432,h,if_true,hhaar e rfl h]
end
end Step17Source.Occupied.Marked

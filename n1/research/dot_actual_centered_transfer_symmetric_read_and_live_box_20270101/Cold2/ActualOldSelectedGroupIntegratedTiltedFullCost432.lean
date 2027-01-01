import ActualOldSelectedGroupIntegratedRadiusMass432

/-! Actual one-cs scalar tilt: use the original full incident scalar
bound at this exact weight and Used precision. The positive packet
is carried once to the emitted exterior mass, not once per output.
The original Gamma scalar supplier is a separate receipt. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart I RR:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads

variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
variable (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
variable (Vg:Chart→OldInheritedExt432 M.val)(chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
variable (p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
variable (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
local notation "Raw" =>
  actualOldLaterSelectedGroupRaw432 D SLog mult roles T W0 W agree ho hc Lw allowed
    w A Sraw Zreads I0 cs0 odd y β divisor Vg chart weight
local notation "GroupPrice" =>
  actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw h p divPrice gPrice wo wp I0 cs0
local notation "ScalarDensity" =>
  (fun z:Used→ℝ=>‖weight z‖*‖actualComplexDensity (actualHeldLocalPrecision w A Used y) β z‖)

theorem actualOldSelectedGroupIntegratedTiltedFullCost432
    (s b ρ ρnext λ packet RΓ:ℝ)(hb:0<b)(hs:0≤s)(hρ:0<ρ)(hAbs:h*s+2*Real.sqrt b≤ρ)
    (hρnext:0≤ρnext)(hCarry:ρnext≤h)
    (hPos:∀F∈p,∀J A,0≤F J A)(hDiv:0≤divPrice)(hG:∀B,0≤gPrice B)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (z0:Chart)
    (hPoint:∀out (z:Used→ℝ),
      ‖actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)‖≤GroupPrice out)
    (hInt:∀out,Integrable (fun z:Used→ℝ=>
      actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
        allowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v))
        I0 cs0 out (chart z)*weight z*actualComplexDensity (actualHeldLocalPrecision w A Used y) β z))
    (hScalarInt:Integrable ScalarDensity)
    (hTilt:Real.exp (λ*packet)*(∫z:Used→ℝ,ScalarDensity z)≤RΓ):
    Real.exp (λ*packet)*(∑out:Finset Out,ρnext^out.card*‖Raw out‖)≤
      (divPrice*(∑B:Finset Out,gPrice B)*
        actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I0 cs0*
        (∑j:Fin Lw.count,Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length))*RΓ:=by
  have hExp:0<Real.exp (λ*packet):=Real.exp_pos _
  have hR:(∫z:Used→ℝ,ScalarDensity z)≤RΓ/Real.exp (λ*packet):=
    (le_div_iff₀ hExp).2 (by simpa [mul_comm] using hTilt)
  have hFull:=actualOldSelectedGroupIntegratedFullCost432 D SLog mult roles T W0 W agree ho hc
    Lw allowed w A Sraw Zreads I0 cs0 odd h y hh β divisor Vg chart weight p divPrice gPrice
    wo wp (RΓ/Real.exp (λ*packet)) s b ρ ρnext hb hs hρ hAbs hρnext hCarry hPos hDiv hG
    hwo hwp hopen hpair z0 hPoint hInt hScalarInt hR
  refine (mul_le_mul_of_nonneg_left hFull hExp.le).trans_eq ?_
  field_simp [hExp.ne']
  <;> ring

end
end Step17Source.Occupied.Marked

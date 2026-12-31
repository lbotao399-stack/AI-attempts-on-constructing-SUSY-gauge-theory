import ActualOrdinaryPhysicalRectPairRead432

/-! Exact normalized positive pre-sum X0 incidence prices.
Literal actual rectangle path labels and true physical root
fibres provide all counts. The mean divides by actual L^{4J}. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators
variable {N M:ℕ+}

abbrev ActualRectPairRowPath432 (n:ℕ)(a:ActualStationaryRectPoint432 n):Type:=
  Σ b:ActualStationaryRectPoint432 n,Σ π:FrameOrder,Σ i:Fin 4,
    ActualRectAxisOccurrence432 n a b i

theorem actualRectAxisOccurrenceCardLe432 (n:ℕ)(a b:ActualStationaryRectPoint432 n)(i:Fin 4):
    Fintype.card (ActualRectAxisOccurrence432 n a b i)≤n-1:=by
  simp only [ActualRectAxisOccurrence432,Fintype.card_fin]
  unfold actualRectAxisDifference432
  have ha:=(a i).isLt
  have hb:=(b i).isLt
  omega

theorem actualRectPairRowPathCount432 (n:ℕ)(a:ActualStationaryRectPoint432 n):
    Fintype.card (ActualRectPairRowPath432 n a)≤n^4*24*(4*(n-1)):=by
  simp only [ActualRectPairRowPath432,Fintype.card_sigma]
  calc
    _≤∑b:ActualStationaryRectPoint432 n,∑π:FrameOrder,∑i:Fin 4,n-1:=by
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro π _
      exact Finset.sum_le_sum (fun i _=>actualRectAxisOccurrenceCardLe432 n a b i)
    _=_:=by
      have hπ:Fintype.card FrameOrder=24:=by decide
      simp [ActualStationaryRectPoint432,Fintype.card_fun,hπ,nsmul_eq_mul,mul_assoc]

def actualRectPairNormalizedRowMass432 (n:ℕ)(a:ActualStationaryRectPoint432 n):ℝ:=
  (Fintype.card (ActualRectPairRowPath432 n a):ℝ)/((n:ℝ)^4*24)

theorem actualRectPairNormalizedRowMassBound432 (n:ℕ)(h:0<n)(a:ActualStationaryRectPoint432 n):
    actualRectPairNormalizedRowMass432 n a≤4*((n-1:ℕ):ℝ):=by
  unfold actualRectPairNormalizedRowMass432
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualRectPairRowPath432 n a):ℝ)≤
      (n:ℝ)^4*24*(4*((n-1:ℕ):ℝ)):=by
    exact_mod_cast actualRectPairRowPathCount432 n a
  exact hc.trans_eq (by ring)

def actualX0FirstPhysicalColumnMass432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (e:Paper.Lattice N):ℝ:=
  (Fintype.card (ActualX0FirstPathHit432 (M:=M) step i e):ℝ)/
    ((ActualStationarySide432 step:ℝ)^4*24)

def actualX0MeanPhysicalColumnMass432 (step:ActualOrdinaryHistoryStep)(i:Fin 4)
    (e:Paper.Lattice N):ℝ:=
  (Fintype.card (ActualX0MeanPathHit432 (M:=M) step i e):ℝ)/
    ((ActualStationarySide432 step:ℝ)^4*24*(step.L:ℝ)^(4*step.J))

def actualX0RootIncidenceCap432 (step:ActualOrdinaryHistoryStep):ℕ:=
  ((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4

theorem actualX0FirstPhysicalColumnMassBound432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(i:Fin 4)(e:Paper.Lattice N):
    actualX0FirstPhysicalColumnMass432 (M:=M) step i e≤
      (ActualStationarySide432 step:ℝ)*(actualX0RootIncidenceCap432 step:ℝ):=by
  unfold actualX0FirstPhysicalColumnMass432 actualX0RootIncidenceCap432
  have hn:0<(ActualStationarySide432 step:ℝ):=by
    exact_mod_cast (show 0<ActualStationarySide432 step by unfold ActualStationarySide432;omega)
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualX0FirstPathHit432 (M:=M) step i e):ℝ)≤
      24*((((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4:ℕ):ℝ)*
        (ActualStationarySide432 step:ℝ)^5:=by
    exact_mod_cast actualX0FirstPathColumnCount432 step hNM i e
  exact hc.trans_eq (by ring)

theorem actualX0MeanPhysicalColumnMassBound432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(i:Fin 4)(e:Paper.Lattice N):
    actualX0MeanPhysicalColumnMass432 (M:=M) step i e≤
      (ActualStationarySide432 step:ℝ)*(actualX0RootIncidenceCap432 step:ℝ):=by
  unfold actualX0MeanPhysicalColumnMass432 actualX0RootIncidenceCap432
  have hn:0<(ActualStationarySide432 step:ℝ):=by
    exact_mod_cast (show 0<ActualStationarySide432 step by unfold ActualStationarySide432;omega)
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  apply (div_le_iff₀ (by positivity)).mpr
  have hc:(Fintype.card (ActualX0MeanPathHit432 (M:=M) step i e):ℝ)≤
      24*((((2*actualOrdinaryStationaryPatchRadius432 step)/step.L+1)^4:ℕ):ℝ)*
        (ActualStationarySide432 step:ℝ)^5*((step.L:ℝ)^4*(step.L:ℝ)^(4*(step.J-1))):=by
    exact_mod_cast actualX0MeanPathColumnCount432 step hNM hJ i e
  rw [←pow_add,show 4+4*(step.J-1)=4*step.J by omega] at hc
  exact hc.trans_eq (by ring)

theorem actualX0RootIncidenceCapBound432 (step:ActualOrdinaryHistoryStep):
    actualX0RootIncidenceCap432 step≤(2*step.J+6)^4:=by
  unfold actualX0RootIncidenceCap432 actualOrdinaryStationaryPatchRadius432
  apply Nat.pow_le_pow_left
  have hL:0<step.L:=step.hL
  have hA:(2*((step.J+3)*step.L-1))<(2*step.J+6)*step.L:=by
    have h0:1≤(step.J+3)*step.L:=by positivity
    omega
  have h:= (Nat.div_lt_iff_lt_mul hL).mpr hA
  omega

theorem actualX0CenteredColumnMassBound432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hJ:0<step.J)(i:Fin 4)(e:Paper.Lattice N):
    actualX0FirstPhysicalColumnMass432 (M:=M) step i e+
      actualX0MeanPhysicalColumnMass432 (M:=M) step i e≤
      2*(ActualStationarySide432 step:ℝ)*((2*step.J+6:ℕ):ℝ)^4:=by
  have h1:=actualX0FirstPhysicalColumnMassBound432 step hNM i e
  have h2:=actualX0MeanPhysicalColumnMassBound432 step hNM hJ i e
  have hC:(actualX0RootIncidenceCap432 step:ℝ)≤((2*step.J+6:ℕ):ℝ)^4:=by
    exact_mod_cast actualX0RootIncidenceCapBound432 step
  nlinarith [mul_le_mul_of_nonneg_left hC (by positivity:0≤(ActualStationarySide432 step:ℝ))]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0CenteredColumnMassBound432

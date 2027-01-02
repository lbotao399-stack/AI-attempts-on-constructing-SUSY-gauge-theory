import ActualCorrectedCompactResidualPriceReplayJan02

/-! One genuine price replay of all actual compact leaves on two
Gaussian-field completions with the same original prior/history,
cut and trial wave. This supplies all single-label finite bounds,
not the protected weighted smallness. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open ActualColorLabelMajorantJan02
open scoped Matrix Matrix.Norms.L2Operator
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F' Vs Vs':Paper.GaugeField N)(W W':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (prior:ExplicitGraphState N)(z:ℂ)(hη:0<η)(hK:0<K)
local notation "G"=>explicitIncomingBank prior s F cutF rF a
local notation "G'"=>explicitIncomingBank prior s F' cutF rF a
local notation "uG"=>explicitIncomingLiftIso prior s F F' cutF rF rF a
local notation "L0"=>actualCorrectedCompactLeavesJan02 hs s X F Vs W cutF cutC η K a rX rF rVs rC prior z hη hK
local notation "L1"=>actualCorrectedCompactLeavesJan02 hs s X' F' Vs' W' cutF cutC η K a rX rF rVs rC prior z hη hK
local notation "uE"=>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' uG z z 0 0
local notation "uEp"=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' uG z z
local notation "uEh"=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC G G' uG z z

/-- The exact compact leaf prices for E and the two grouped ends
replay on their actual grouped raw path labels. The other S/A/free
prices are literally the same fixed scalar functions. -/
theorem actualCorrectedCompactAllGroupedLeavesReplayJan02 :
    PriceAgree uE L0.Eprice L1.Eprice ∧
    (∀i j p,L0.EpDiff.price i j p=L1.EpDiff.price i j (uEp.shape i j p)) ∧
    (∀i j p,L0.EhDiff.price i j p=L1.EhDiff.price i j (uEh.shape i j p)):=by
  let sf:=actualSmoothColumnCompactPriceJan02 (N:=N)(M:=M) s (fun _=>1) cutF rX a
  let af:=actualCorrectorCompactPriceJan02 (N:=N)(M:=M) hs s (fun _=>1) cutF rX a 0
  let pf:=actualHistoryProjectionCompactBlockPriceJan02 hs (fun _=>1) cutF η K rF 1 a hη hK
  let hf:=actualHistoryProjectionCompactBlockPriceJan02 (hs++[s]) (fun _=>1) cutC η K rC s.L a hη hK
  have hs0:PriceAgree (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
        (actualOldHistoryCurrentS432 s X' cutF a rX)) L0.Sprice L1.Sprice:=by intro i j p;rfl
  have ha0:PriceAgree (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s 0 X cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s 0 X' cutF rX a)) L0.Aprice L1.Aprice:=by intro i j p;rfl
  have hp0:=actualHistoryProjectionCompactPriceReplayJan02 hs F F' cutF η K a rF rF 1 hη hK
  have hh0:=actualHistoryProjectionCompactPriceReplayJan02 (hs++[s]) W W' cutC η K a rC rC s.L hη hK
  have hg0:=actualExplicitIncomingCompactPriceReplayJan02 prior s F F' cutF rF rF a
  have hpf:=actualHistoryProjectionCompactPriceReplayJan02 hs (fun _=>1) (fun _=>1) cutF η K a rF rF 1 hη hK
  have hhf:=actualHistoryProjectionCompactPriceReplayJan02 (hs++[s]) (fun _=>1) (fun _=>1) cutC η K a rC rC s.L hη hK
  have he:PriceAgree uE L0.Eprice L1.Eprice:=
    actualCorrectedCompactResidualPriceReplayJan02 hs s X X' F F' W W'
      cutF cutC η K a rX rF rC G G' uG z
      L0.Sprice L1.Sprice L0.P0price L1.P0price L0.Hprice L1.Hprice
      L0.Ginprice L1.Ginprice L0.Aprice L1.Aprice sf pf hf af
      hs0 hp0 hh0 hg0 ha0 hpf hhf
  let eFlat:=actualCorrectedSymCompactResidualPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G.scale 0) 0 sf pf hf (L0.Ginprice.scale 0) af sf pf hf af
    (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))
  let eFlat':=actualCorrectedSymCompactResidualPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G'.scale 0) 0 sf pf hf (L1.Ginprice.scale 0) af sf pf hf af
    (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))
  have hef:=actualCorrectedCompactResidualPriceReplayJan02 hs s
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G.scale 0) (G'.scale 0) (uG.scale 0 0) 0
    sf sf pf pf hf hf (L0.Ginprice.scale 0) (L1.Ginprice.scale 0) af af sf pf hf af
    (priceAgree_refl sf) hpf hhf (priceAgree_scale uG hg0 0) (priceAgree_refl af) hpf hhf
  let raw0:=actualCorrectedSymCompactRawWickPriceJan02 hs s X F W cutF cutC η K a rX rF rC G z
    L0.Sprice L0.P0price L0.Hprice L0.Ginprice L0.Aprice L0.Eprice
  let raw1:=actualCorrectedSymCompactRawWickPriceJan02 hs s X' F' W' cutF cutC η K a rX rF rC G' z
    L1.Sprice L1.P0price L1.Hprice L1.Ginprice L1.Aprice L1.Eprice
  let flat0:=actualCorrectedSymCompactRawWickPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G.scale 0) 0 sf pf hf (L0.Ginprice.scale 0) af eFlat
  let flat1:=actualCorrectedSymCompactRawWickPriceJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G'.scale 0) 0 sf pf hf (L1.Ginprice.scale 0) af eFlat'
  have hraw:=actualCorrectedRawWickPriceReplayJan02 hs s X X' F F' W W' cutF cutC η K a rX rF rC
    G G' uG z L0.Sprice L1.Sprice L0.P0price L1.P0price L0.Hprice L1.Hprice
    L0.Ginprice L1.Ginprice L0.Aprice L1.Aprice L0.Eprice L1.Eprice hs0 hp0 hh0 hg0 ha0 he
  have hflat:=actualCorrectedRawWickPriceReplayJan02 hs s
    (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rF rC (G.scale 0) (G'.scale 0) (uG.scale 0 0) 0
    sf sf pf pf hf hf (L0.Ginprice.scale 0) (L1.Ginprice.scale 0) af af eFlat eFlat'
    (priceAgree_refl sf) hpf hhf (priceAgree_scale uG hg0 0) (priceAgree_refl af) hef
  exact ⟨he,
    actualCorrectedParticleCompactPairReplayJan02 hs s X X' F F' W W' cutF cutC η K a rX rF rC
      G G' uG z raw0.Ep raw1.Ep flat0.Ep flat1.Ep hraw.1 hflat.1,
    actualCorrectedHoleCompactPairReplayJan02 hs s X X' F F' W W' cutF cutC η K a rX rF rC
      G G' uG z raw0.Eh raw1.Eh flat0.Eh flat1.Eh hraw.2 hflat.2⟩

end
end Step17Source.Occupied.Marked

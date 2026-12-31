import LatticeDag.Energy.Family
import XuGap.OriginalU05ActualFluxSign851

/-! Original EnergyNonneg literal arbitrary-c, all δ leaf.
One counterexample sequence carries its OWN original physical
LimitsAt data. Lower calibration and finite fixed-cell m compactness
are explicit actual-source obligations. No selected pressure
weight, no already-zero energy, no target doubled regulator. -/
noncomputable section
namespace LatticeDag.Energy
open Filter Topology Set MeasureTheory
open scoped BigOperators

variable {fam:CouplingFamily}(S:Disk fam)

/-- One actual bad-family witness, on the same original massless
A/P physical data and arbitrary strict cutoff subsequence. -/
structure OriginalDeficitWitness (i:ℕ) where
  δ:ℝ
  inside:δ∈Ioo fam.lo fam.hi
  c:ℕ→ℕ
  mono:StrictMono c
  H r e:ℝ
  limits:LimitsAt S δ i c H r e

/-- Supply the actual fixed-cell current calibration and its
limiting flux functions on the counterexample sequence. This is
NOT given by Disk alone. The normalized current a and scalar m
must be the actual calibrated original old marked word limits.
No convergence of the auxiliary comparison vacuum required. -/
structure OriginalFixedCellSignRead (K ε:ℝ)
    (i:ℕ→ℕ)(w:∀j,OriginalDeficitWitness S (i j)) where
  a m:ℕ→ℝ
  equation:∀j,(w j).e= -m j/a j
  lower:ℝ
  lower_pos:0<lower
  lower_bound:∀j,lower≤a j
  sub:ℕ→ℕ
  sub_mono:StrictMono sub
  mlim:ℝ
  convergence:Tendsto (fun j=>m (sub j)) atTop (𝓝 mlim)
  epsFar C D E:ℝ
  epsFar_nonneg:0≤epsFar
  epsFar_small:epsFar<2/5
  C_nonneg:0≤C
  D_nonneg:0≤D
  E_nonneg:0≤E
  f h:ℝ→ℝ→ℝ
  A:ℝ→ℝ
  f_cont:∀R≥1,Continuous (f R)
  h_cont:∀R≥1,Continuous (h R)
  far:∀R≥1,∀x:ℝ,0<x→x≤1→f R x≤C*R^(-2:ℝ)*x^(-3-epsFar:ℝ)
  taylor:∀R≥1,∀s:ℝ,0<s→s≤1→∀x:ℝ,0≤x→x≤s→
    f R x≤f R s+D*R^(2:ℝ)*s^2
  hneg:∀R≥1,∀x≥1,x≤2→h R x≤0
  Apos:∀R≥1,0≤A R
  balance:∀R≥1,2*A R≤-2*mlim+
    2*(∫ x in (0:ℝ)..1,f R x)+2*(∫ x in (1:ℝ)..2,h R x)+E*R^(-2:ℝ)

theorem originalFixedCellSignRead_contradiction {K ε:ℝ}
    {i:ℕ→ℕ}{w:∀j,OriginalDeficitWitness S (i j)}
    (h:OriginalFixedCellSignRead S K ε i w)(hε:0<ε)
    (hbad:∀j,ε< -(w j).e):False:=by
  have hlower:∀j,ε*h.lower≤h.m j:=by
    intro j
    have ha:0<h.a j:=h.lower_pos.trans_le (h.lower_bound j)
    have heq:=h.equation j
    have hj:=hbad j
    rw [heq,neg_div,neg_neg] at hj
    exact (mul_le_mul_of_nonneg_left (h.lower_bound j) hε.le).trans
      ((lt_div_iff₀ ha).mp hj).le
  have hlim:ε*h.lower≤h.mlim:=
    ge_of_tendsto h.convergence (Eventually.of_forall (fun j=>hlower (h.sub j)))
  have hs:=XuGap.NativeSchwartz.originalU05ActualFluxSign851
    h.mlim h.epsFar h.C h.D h.E h.epsFar_nonneg h.epsFar_small
    h.C_nonneg h.D_nonneg h.E_nonneg h.f h.h h.A
    h.f_cont h.h_cont h.far h.taylor h.hneg h.Apos h.balance
  nlinarith [mul_pos hε h.lower_pos]

/-- The exact missing physical source is one fixed-cell sign read
for any actual bad original witness sequence; all algebra and
limit sign receiving steps are downstream. This direct version is for actual Ward/data at each original
witness. Dense good-coupling replacement changes the actual
witness, and is handled by the separate theorem below. -/
theorem originalEnergyNonneg_of_fixedCellSources
    (phys:∀K ε:ℝ,0<ε→∀i:ℕ→ℕ,StrictMono i→
      ∀w:∀j,OriginalDeficitWitness S (i j),
      (∀j,(w j).H≤K)→(∀j,ε< -(w j).e)→
      Nonempty (OriginalFixedCellSignRead S K ε i w)):
    EnergyNonneg S:=by
  intro K ε hε
  by_contra hnon
  have hfreq:∃ᶠ i in atTop,∃w:OriginalDeficitWitness S i,
      w.H≤K ∧ ε< -w.e:=by
    change ¬∀ᶠ i in atTop, ¬∃ w:OriginalDeficitWitness S i,
      w.H≤K ∧ ε< -w.e
    intro hgood
    apply hnon
    filter_upwards [hgood] with i hi
    intro δ hδ c hc H r e hlim hH
    by_contra hn
    exact hi ⟨⟨δ,hδ,c,hc,H,r,e,hlim⟩,hH,lt_of_not_ge hn⟩
  obtain ⟨i,hi,hw⟩:=extraction_of_frequently_atTop hfreq
  choose w hw using hw
  obtain ⟨read⟩:=phys K ε hε i hi w (fun j=>(hw j).1) (fun j=>(hw j).2)
  exact originalFixedCellSignRead_contradiction S read hε (fun j=>(hw j).2)

/-- Dense good-coupling replacement version. New witnesses are
literal LimitsAt of the SAME Disk and same periods, possibly
different interior δ and further strict cutoff extractions. No
equation e=-m/a for the old exceptional δ is falsely inferred.
Actual analytic ratio/deficit continuity supplies the replacements
with K+1 and ε/2 before the physical fixed-cell read. -/
theorem originalEnergyNonneg_of_goodFixedCellSources
    (phys:∀K ε:ℝ,0<ε→∀i:ℕ→ℕ,StrictMono i→
      ∀w:∀j,OriginalDeficitWitness S (i j),
      (∀j,(w j).H≤K)→(∀j,ε< -(w j).e)→
      ∃w':∀j,OriginalDeficitWitness S (i j),
        (∀j,(w' j).H≤K+1) ∧ (∀j,ε/2< -(w' j).e) ∧
          Nonempty (OriginalFixedCellSignRead S (K+1) (ε/2) i w')):
    EnergyNonneg S:=by
  intro K ε hε
  by_contra hnon
  have hfreq:∃ᶠ i in atTop,∃w:OriginalDeficitWitness S i,
      w.H≤K ∧ ε< -w.e:=by
    change ¬∀ᶠ i in atTop, ¬∃ w:OriginalDeficitWitness S i,
      w.H≤K ∧ ε< -w.e
    intro hgood
    apply hnon
    filter_upwards [hgood] with i hi
    intro δ hδ c hc H r e hlim hH
    by_contra hn
    exact hi ⟨⟨δ,hδ,c,hc,H,r,e,hlim⟩,hH,lt_of_not_ge hn⟩
  obtain ⟨i,hi,hw⟩:=extraction_of_frequently_atTop hfreq
  choose w hw using hw
  obtain ⟨w',_,hbad,⟨read⟩⟩:=
    phys K ε hε i hi w (fun j=>(hw j).1) (fun j=>(hw j).2)
  exact originalFixedCellSignRead_contradiction S read (half_pos hε) hbad

end LatticeDag.Energy
#print axioms LatticeDag.Energy.originalEnergyNonneg_of_fixedCellSources
#print axioms LatticeDag.Energy.originalEnergyNonneg_of_goodFixedCellSources

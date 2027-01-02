import ActualSmoothStartupValueJan02

/-! Actual common Spine/Month preparation with the new fixed physical
start. Reuse old Bon.can, prices, pilots and actual Service; solve the
new Branch rather than transplanting any old bet or fitted history.
Source candidate pending native elaboration. -/
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate SU
open scoped Mew

variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
  {V : Grace K R L} {d h x delay:ℝ} {m N B:Side}
  {U:Grasp V.U B d} {W:GivenX V U} {J:Robes N V W} {q:Chi}
  {D C R0:ℝ→ℝ} {N0 k:ℕ} {P:Prescription R B}
  {T: Month x 1 6 2 N0 V W} {ht:T.q≤m.val}
  {S:Cape m B R.L} {f:ℕ→ℝ}

local notation "Old" => (Actual T ht S f k)
local notation "Sp" => (ActualSpine T ht S f k)
def newSmoothActualJan02 (kfun:ℝ→ℝ) (κ:ℝ) : Branch W m k x N0 :=
  ⟨Sp,T,actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ⟩

/-- Preserve original complete preparation and replace only the top
array and its analyticity/price receipts. -/
lemma newSmoothBonFromOldJan02
    (a:Old.Bon J q h D delay) (kfun:ℝ→ℝ) (κ:ℝ)
    (cap:∀ b, enters (hat R.L x k) b →
      Both (Charged (T.a k) (vanilla _) K.j R.L.val h
        (dleaf R.L (hat R.L x k)/1000))
        (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ b))
    (film:∀ Z:Set ℂ,IsOpen Z→∀ b:ℂ→ℂ,
      (∀ z∈Z, enters (hat R.L x k) (b z))→DifferentiableOn ℂ b Z→
      HoloCorr Z (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ∘b)) :
    (newSmoothActualJan02 (ht:=ht) (S:=S) (f:=f) (k:=k) kfun κ).Bon J q h D delay := by
  refine ⟨a.can,a.late,a.prices,a.pilots,?_,film⟩
  intro b hb
  have he := cap b hb
  rw [←Sp.last.top] at he
  refine ⟨he,fun hr=>?_⟩
  have hb':b=(b.re:ℂ):=by apply Complex.ext <;> simp [hr]
  change (actualScalarTopStartJan02 _ _ _ _ b).2=0
  rw [hb']
  exact actualScalarTopRealJan02 _ _ _ _ _

/-- The actual selected roof/side from the original CanCape supplies
the smooth value proof a.e.; the old sharp source is only a witness
of this common geometry, not the represented physical density. -/
lemma newSmoothRepFromSplitJan02
    (a:Old.Bon J q h D delay) (kfun:ℝ→ℝ) (κ:ℝ)
    (hRoof:∀ g:SU.E,kfun (trace (SU.fund g)).re≠0 →
       SU.group.chord g≤J.k)
    (hSplit:∀ (β:ℝ)(v:Orbit (cell m B R.L k)),
       Rue.FleetS (T.a k).threshold v.1 →
       Complex.exp (-(↑((V.L.path 0).inChannels K.top.clip (T.a k) β v.1):ℂ)+
           smoothFaceExponentJan02 (T.a k) K.top.clip kfun κ β v.1) *
       (smoothOwnerProductJan02 (T.a k) K.top.clip kfun κ β v.1:ℂ)=
       (∏ p:Face (Per (More (cell m B R.L k))),
          let g:=faceValue v.1 p
          Real.exp (-(β-2*κ)*SU.group.price g) *
             (kfun (trace (SU.fund g)).re/kfun 2):ℝ)) :
    (newSmoothActualJan02 (ht:=ht) (S:=S) (f:=f) (k:=k) kfun κ).
      RepresentsPhysicalJan02 P kfun κ := by
  apply scalarPhysicalRepJan02 Sp T kfun κ
  intro β
  let t := a.can.cape k
  have roof : Roof _ J.k J.roomX J.n (Sp.loom k) := t.paid
  have hRound : U.roundZ≤(cell m B R.L k).val := J.gran.trans t.size
  filter_upwards [ae_fleet (a.can.isle k)] with v hv
  exact smoothPhysicalTopValueJan02 (T.a k) κ β kfun (Sp.loom k)
      v roof hRound hv hRoof (hSplit β v hv)

/-- Select a new actual fixed point on this SAME common Spine, with
its own beta/fee/wave arrays and genuine physical startup. -/
lemma newSmoothPreparedFromOldJan02
    (H:Service V U W J q h D C R0 P N0 delay)
    (a:Old.Bon J q h D delay) (kfun:ℝ→ℝ) (κ:ℝ)
    (cap:∀ b, enters (hat R.L x k) b →
      Both (Charged (T.a k) (vanilla _) K.j R.L.val h
        (dleaf R.L (hat R.L x k)/1000))
        (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ b))
    (film:∀ Z:Set ℂ,IsOpen Z→∀ b:ℂ→ℂ,
      (∀ z∈Z, enters (hat R.L x k) (b z))→DifferentiableOn ℂ b Z→
      HoloCorr Z (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ∘b))
    (rep:(newSmoothActualJan02 (ht:=ht) (S:=S) (f:=f) (k:=k) kfun κ).
      RepresentsPhysicalJan02 P kfun κ) :
    ∃ p:PhysicalParcelJan02 J q h D C R0 T ht S
        (rho x C R m B) f k kfun κ,
      PhysicalParcelJan02.Prepared ht
        (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ)
        kfun κ P delay p := by
  have hg := newSmoothBonFromOldJan02 a kfun κ cap film
  obtain ⟨b,hb⟩ := Branch.existsSolve H hg (z:=0)
    (by rw [abs_zero]; exact Branch.Rx_pos (a.prices x le_rfl).grade)
  obtain ⟨p,hp⟩ := PhysicalParcelJan02.send ht
    (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ) kfun κ hg H hb rep
  exact ⟨p,hg,b,hb,hp⟩
end YM.CF.Py.Rate

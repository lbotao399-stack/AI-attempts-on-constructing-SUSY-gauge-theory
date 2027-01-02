import YM.CF.Vp929.Ladder.Exponent
import YM.CF.Vp929.Ladder.CommonReference
/-! Reference calculation on the whole geometric ladder. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 24000
set_option linter.unusedSectionVars false
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
attribute [local instance] opCStarAlgebra
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate Branch
open scoped Mew
variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group} {V : Grace K R L}
variable {d h x delay : ℝ} {D C R0 : ℝ → ℝ} {m m' N B : Side} {U : Grasp V.U B d} {W : GivenX V U} {J : Robes N V W} {q : Chi}
  {P : Prescription R B} {N0 k k' : ℕ} {T : Month x 1 6 2 N0 V W}
  (H : Service V U W J q h D C R0 P N0 delay)
  (hh : 1 ≤ h)
  (hp : ((R.L.val:ℝ)^4)⁻¹ < VolumeRate.propagation)
local notation "ℓ" => R.L
local notation "M" => oYY V N0 J x
local notation "pE" => (dleaf R.L x/1000+dleaf R.L (hat R.L x 1)/1000 + C x/(R.L.val:ℝ)^4)

/-! Candidate direct port of the native analytic reach induction. The
physical fixed scalar reference is shared by every genuine branch. -/
open Branch
variable {z E a : ℝ} (w : Walker T J z delay D)
variable (ref : Reference B)

def ReferenceFactory : Prop :=
  ∀ {m : Side} {k : ℕ} (A : Spine W m k), A.Can J q T →
  A.last.music z → ∃ F, let C' : Branch W m k x N0 := ⟨A,T,F⟩;
    C'.Bon J q h D delay ∧ ReferenceStart C' ref

variable (factory : ReferenceFactory (T:=T) (z:=z) (delay:=delay)
    (J:=J) (q:=q) (h:=h) (D:=D) ref)
section
omit hp
include H hh w factory
local notation "Z" => Branch.stopEarn T
/-- Downward extension (prove by induction how far we can reach *up* from the stopping volume).
We use n=m*sched etc later; here y is the reference aperture argument at top, with BudgetPoint u
at that hat, carried unchanged across all lower steps. k is total height of current branch. -/
theorem reach_reference {F_:(s:Side)→Scree.Loom s→Prop} (pF:RackedΛ F_ J) (p0 : ∀ (X : GramM (cell (oYY V N0 J x) B R.L 0)) (S : Scree.Loom (cell (oYY V N0 J x) B R.L 0)), RoomAt (h:=h) J N0 x X S → E ≤ ‖compensated U X S‖)
    (he : Real.exp (-a) ≤ E) (ha : 0≤a) (Ht : -a≤ Branch.stopEarn T) (Hz : VolumeRate.propagation * (Branch.stopEarn T + a) > Branch.stopEarn T + pE + a / (R.L.val:ℝ)^4)
    {y : ℝ}
    (l : ℕ) (hk : 0<k) (hm : m=rung R (oYY V N0 J x) l)
    (hl : y ≤ hat R.L x k) (hu : hat R.L x (k+l) ≤ 4/3*y)
    (A : Branch W m k x N0) (v : A.T=T) (p : A.Bon J q h D delay) (t : A.RepresentsReference P ref)
    (F : Record A P) : ∃ x : ℝ, |x|≤1/8 ∧ Real.exp (-a*sites (cell m B R.L 0)) ≤ ‖F.f x‖ := by
  induction l generalizing m k with
  | zero =>
    have hm: m=M := by simpa [rung,Vale.mesh] using hm
    refine ⟨0,by norm_num,?_⟩; rw [Complex.ofReal_zero]; exact (Real.exp_monotone (by nlinarith [sites_pos (cell m B R.L 0)])).trans (he.trans (Branch.in_window H hh p hm p0 F))
  | succ l ih =>
    let m':= rung R M l
    have hM : m=m'*ℓ:= by rw [hm]; exact mesh_succ ..
    let A0:= mesh (seat_u V J x N0) ℓ l; have hb' : J.h ≤ A0.val := le_trans (by change _ ≤ J.h+_+1; omega) (mesh_ge ..); have hm' : m'=A0*N:= Month.ruler ..
    have ps : ∃ S : Scree.Loom (cell m' B ℓ 0), RocketV V (mesh m' ℓ 0) (mesh m' ℓ 1) U W J S (apt m' B ℓ 0) q ∧ F_ _ S := by
      rw [hm']; refine gowns pF q (mesh A0 ℓ 0) _ _ (Month.ruler ..) (Grace.Robes.stretch J hb' _) ?_ _ rfl
      rw [Month.ruler,show 1=0+1 from rfl,mesh_succ]

    obtain ⟨S',hp',_⟩:=ps; have hv': (oYY V N0 J x).val ≤ m'.val := mesh_ge ..; have hv : (oYY V N0 J x).val ≤ m.val := hm ▸ mesh_ge ..
    obtain ⟨A₁,t',hf,hA⟩:= extend_under A.toSpine (p.can) hM (w.sizeC.trans hv') (commonFreq w.tiny (n:=0) (n':=0) (k:=l) le_rfl) S' hp' ((v.symm ▸ w.size).trans hv') (w.large.trans hv')
    have kw : hat R.L x (k+1+l) ≤ 4/3*y := by rw [show k+1+l=k+(l+1) by omega]; exact hu
    obtain ⟨U',hT⟩:= factory A₁ (show A₁.Can J q T from v ▸ hA) (w.music hv' _ _)
    let A':= (⟨A₁,T,U'⟩:Branch W m' (k+1) x N0); obtain ⟨F'⟩:= Branch.history H hh (A:=A') hT.1
    let V':= sites (cell m B ℓ 0); let s:= (R.L.val:ℝ)^4; have hV: 0 < V' := zero_lt_one.trans_le (sites_pos _); have e:= ih (by omega : 0<k+1) (show m'=rung R M l from rfl) (hl.trans (hat_mono k.le_succ)) kw A' rfl hT.1 (represents_of_referenceStart P A' ref hT.2) F'
    have hS: s≠0:= pow_ne_zero _ (by exact_mod_cast R.L.property.ne'); have hg: V'/s=sites (cell m' B ℓ 0):= by
      apply (div_eq_iff hS).mpr; exact (congrArg (fun m=> sites (mid m B)) (t'.mesh 0)).trans (sites_step ..)
    refine hop V' s Z pE a hV Ht Hz F.f F'.f F.ana (v ▸ F.budget) (hg.symm ▸ e) ?_
    intro y hy
    let r:= Rx x; have he':0<r:= Rx_pos (w.prices _ le_rfl).grade; have hY: |y*r| ≤ r/8:= by rw [abs_mul,abs_of_pos he']; nlinarith
    obtain ⟨g',Hg⟩:= Branch.existsSolve H hT.1 (z:=y*r) (by linarith)
    obtain ⟨τ,b,pτ,qτ,hτ⟩:= Branch.pay_next_same H (zero_le_one.trans hh) hk p hT.1 t' (fun h h' e=>commonTopReference P t' h h' e ref t (represents_of_referenceStart P A' ref hT.2)) (w.allow hv' _ _ (by omega)) (y*r) hY (show Solved P A' _ g' from Hg)
    change |τ| ≤ r/4 at pτ
    refine ⟨τ/r,by rw [abs_div,abs_of_pos he']; apply (div_le_iff₀ he').2; linarith,?_⟩
    have hp:= range_scale (x:=x) (w.prices _ le_rfl).grade (t:=τ/r); rw [div_mul_cancel₀ τ he'.ne'] at hp; rw [F'.real y ((range_scale (w.prices _ le_rfl).grade).mpr (by linarith)) g' Hg,F.real (τ/r) (hp.mpr (by linarith)) b (by convert qτ; exact div_mul_cancel₀ τ he'.ne')]; rw [neg_mul]; exact hτ
end
include H hh w factory hp
theorem uniform_slit_reference {F_:(s:Side)→Scree.Loom s→Prop}(pF:RackedΛ F_ J) (p0 : ∃ u > (0:ℝ), ∀ (X : GramM (cell (oYY V N0 J x) B R.L 0)) (S:Scree.Loom (cell (oYY V N0 J x) B R.L 0)), RoomAt (h:=h) J N0 x X S → u ≤ ‖compensated U X S‖) :
    ∃ a : ℝ, ∀ l k : ℕ, ∀ (A : Branch W (rung R M l) k x N0), 0<k → hat R.L x (k+l) ≤ 4/3*hat R.L x k → A.T=T → A.Bon J q h D delay → A.RepresentsReference P ref →
    ∀ F : Record A P, ∃ x' : ℝ, |x'| ≤ 1/8 ∧ Real.exp (-a*sites (cell (rung R M l) B R.L 0)) ≤ ‖F.f x'‖ := by
  obtain ⟨c,hc,Hc⟩:= p0; obtain ⟨a,ha,hA,t,z⟩:= barrier hc (pow_pos (Nat.cast_pos.mpr R.L.property) 4) hp (stopEarn T) pE
  refine ⟨a,fun l k A hk p u v s=> reach_reference H hh w ref factory pF Hc z ha hA t l hk rfl le_rfl p A u v s⟩
end YM.CF.Py.Rate

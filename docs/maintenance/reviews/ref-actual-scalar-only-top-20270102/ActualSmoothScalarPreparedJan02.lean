import ActualSmoothScalarForceJan02
import ActualSmoothRegBudgetJan02
import ActualSmoothCommonTopJan02
import ActualSmoothDeliveryJan02

/-! The actual scalar-only branch on the original Spine and Month.
This source candidate still requires elaboration and the explicit native
IncX/Ionic/mintv and scalar source equality proofs. No old sharp parcel is
reclassified. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 24000
noncomputable section
namespace YM.CF.Py.Rate
open Function NormedSpace Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree Push.SectorMeasure AnalyticBridge.LocalGaussianLaws
open CF.Appel CF.Newt CF.Char CF.Neige CF.Summit Next Next.Fluctuations Next.SectorChange Next.SectorChange.Rows Next.SectorChange.Wisps Next.SectorChange.Schur MultiNext.SignedSource Lyre Banjo Analysis Pressure AnalyticBridge.MarginalMultiplier3b1d PatchReads SectorNext.Remainder SectorNext.Remainder.Scales Planned.AtomRegular Extra.Iteration Extra.Iteration.Scales
open Skye Scree
open scoped Topology ContDiff BigOperators InnerProductSpace Matrix MatrixOrder Kronecker Classical Matrix.Norms.L2Operator ComplexConjugate
open AnalyticBridge.Annulus1AD Ac Esti
open Atala Forge Cloak Rill Hive Fock Stilo Palot Scion
open Cube Lat Tenant Tulip
open Pastry Hake Levier Urn Peaks Fock Laic Branch Drapes
attribute [local instance] opCStarAlgebra
open Rush Scroll Paige Vault Phase Acorn Spire
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Ione Beau Haro Cascade Fief VolumeRate
open scoped Mew
open SplitFlag

variable {n:Side}
def actualSmoothRegPairJan02 (p : BudgetPoint) (clip : Clip) (kfun : ℝ→ℝ)
    (κ : ℝ) (z : ℂ) : Pair (RegBudget n) :=
  let e := actualSmoothRegBudgetJan02 (n:=n) kfun κ p.threshold clip.direct
  ((1/2:ℂ) • (e z + e (star z)), (1/(2*Complex.I):ℂ) • (e z-e (star z)))

def actualScalarTopStartJan02 (p : BudgetPoint) (clip : Clip) (kfun : ℝ→ℝ)
    (κ : ℝ) (z : ℂ) : Pair (Corr n) :=
  let E := actualSmoothRegPairJan02 (n:=n) p clip kfun κ z
  let F := smoothScalarTopTagJan02 (n:=n) clip p kfun κ z
  ((E.1,F.1.2),(E.2,F.2.2))

lemma actualScalarTopRealJan02 (p : BudgetPoint) (clip : Clip) (kfun : ℝ→ℝ)
    (κ β : ℝ) : (actualScalarTopStartJan02 (n:=n) p clip kfun κ β).2=0 := by
  unfold actualScalarTopStartJan02 actualSmoothRegPairJan02
  exact Prod.ext (by simp) (congrArg Prod.snd (smoothScalarTopRealJan02 clip p kfun κ β))

/-- Exact assembly of the two distinct budget halves at the original
common dleaf/1000; no addition of inc and dark budgets. The actual regular
proof is separate from the scalar forced proof. -/
lemma actualScalarTopChargedJan02 (p : BudgetPoint) (clip : Clip) (kfun : ℝ→ℝ)
    (κ : ℝ) (z : ℂ) (j L : ℕ) (h a : ℝ)
    (hReg : ∀ r : Bool, let E := actualSmoothRegPairJan02 (n:=n) p clip kfun κ z
        let F := if r then E.2 else E.1
        IncX Utrue F p h a ∧ Ionic p L F ∧
        Sour.BondL.mintv (treeΘ p L) j (vanilla n).M F)
    (hDark : ∀ r : Bool, let F := smoothScalarTopTagJan02 (n:=n) clip p kfun κ z
        Dark Utrue (if r then F.2.2 else F.1.2) p h a) :
    Both (Charged p (vanilla n) j L h a) (actualScalarTopStartJan02 p clip kfun κ z) := by
  have e0 := hReg false; have e1 := hReg true
  have f0 := hDark false; have f1 := hDark true
  exact ⟨⟨⟨e0.1,f0⟩,e0.2.1,e0.2.2⟩,⟨⟨e1.1,f1⟩,e1.2.1,e1.2.2⟩⟩

variable {K : Teller SU.group} {R : Patch} {L : ChartRatio SU.group}
  {V : Grace K R L} {d : ℝ} {m N B : Side}
  {U : Grasp V.U B d} {W : GivenX V U}
  {J : Robes N V W} {q : Chi} {h x delay : ℝ} {D C R0 : ℝ→ℝ}
  {N0 k : ℕ} {P : Prescription R B}

/-- The literal top scalar only. This is the final denZ substitution:
native betaL, board, zero slip and reference are retained exactly.
Its two local inputs are explicit scalar equalities from the original
signed channel split and the new registry, not an assumed RG history. -/
theorem scalarPhysicalDenZJan02
    (p : BudgetPoint) (κ β : ℝ) (kfun : ℝ→ℝ)
    (S : Loom (mid m B)) (v : Orbit (mid m B))
    (roof : Roof _ J.k J.roomX J.n S)
    (hRound : U.roundZ≤(mid m B).val)
    (u : ℝ) (w : ℂ)
    (hE : exponentL p (actualScalarTopStartJan02 p K.top.clip kfun κ β).1.1 v.1
        = hollow w)
    (hK : fueled p (actualScalarTopStartJan02 p K.top.clip kfun κ β).1.2 v
        = hollow (u:ℂ))
    (hScalar : Complex.exp (-(↑((V.L.path 0).inChannels K.top.clip p β v.1):ℂ)+w) *
        (u:ℂ) =
      (∏ a : Face (Per (More (mid m B))),
       let g := faceValue v.1 a
       Real.exp (-(β-2*κ)*SU.group.price g) *
         (kfun (Matrix.trace (SU.fund g)).re / kfun 2) : ℝ))
    (hRaw : u≠0 → flags J.k v.1=∅) :
    denZ (construct p (V.L.path 0) K.top.clip (vanilla _) β
      (actualScalarTopStartJan02 p K.top.clip kfun κ β).1 0) U S v
      = actualSmoothBareRawJan02 (U:=U) kfun κ β v := by
  let Z := spar K.j babyM (S v)
  have hz : IsStarProjection Z :=
    (U.broadness _ hRound _).projection _ (roof.paid _)
  unfold denZ GramM.betaL GramM.H0 GramM.board
  rw [show (construct _ _ _ _ _ _ _).slip=(0:RegBudget (mid m B)) from rfl,
    Vale.still_Footprint,add_zero,hE,hK]
  rw [show (construct _ _ _ _ _ _ _).J.I=0 from rfl,Vale.pig_b,sub_zero,
      show (construct _ _ _ _ _ _ _).J=vanilla _ from rfl,
      Vale.curtain U J.n S roof hRound]
  -- scalar exponential/cook in the same algebra
  have hBoard : exp (hollow w:Cipher (mid m B))*hollow (u:ℂ)=
      hollow (Complex.exp w*(u:ℂ)) := by
    change exp (w • (1:Cipher (mid m B))) * ((u:ℂ) • 1)=
      (Complex.exp w*(u:ℂ)) • 1
    rw [NormedSpace.exp_smul_one_eq_smul_one,smul_mul_smul_comm,one_mul]
  rw [hBoard,show spar K.j babyM (S v)=Z from rfl,tank_eq Z _ hz]
  have hTank : (nursery Z hz).cook (hollow (Complex.exp w*(u:ℂ)))=
      (Complex.exp w*(u:ℂ)) • (1:FC (Single (mid m B))) := by
    change (nursery Z hz).cook ((Complex.exp w*(u:ℂ)) • 1)=_
    rw [map_smul,map_one]
  rw [hTank,acts_smul,act_one,smul_smul]
  have hmul : Complex.exp (0-↑((V.L.path 0).inChannels K.top.clip p β v.1))*
      (Complex.exp w*(u:ℂ)) =
       Complex.exp (-(↑((V.L.path 0).inChannels K.top.clip p β v.1):ℂ)+w)*(u:ℂ) := by
    rw [zero_sub,Complex.exp_add,mul_assoc]
  rw [hmul]
  by_cases hu : u=0
  · have hp := hScalar.symm
    rw [hu,Complex.ofReal_zero,mul_zero] at hp ⊢
    unfold actualSmoothBareRawJan02
    rw [hp,zero_smul,zero_smul]
  · have hS : S v=v.1 :=
      funext fun i => roof.lamp v.1 v.2 i (by simp [hRaw hu])
    rw [hS,hScalar]
    rfl

/-- The only start used by all actual trials of this fixed physical
cutoff. It uses the same Month and same original physical Spine. -/
def scalarPhysicalBranchJan02 (A : Spine W m k) (T : Month x 1 6 2 N0 V W)
    (kfun : ℝ→ℝ) (κ : ℝ) : Branch W m k x N0 :=
  ⟨A,T,actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ⟩

lemma scalarPhysicalBonJan02 (A : Spine W m k) (T : Month x 1 6 2 N0 V W)
    (kfun : ℝ→ℝ) (κ : ℝ)
    (c : A.Can J q T) (e : ∀ y ≥ x, Prices R.L D y)
    (hp : delay ≤ x) {z : ℝ} (hz : A.last.music z) (hx : 8*z ≤ x)
    (cap : ∀ b, enters (hat R.L x k) b →
      Both (Charged (T.a k) (vanilla _) K.j R.L.val h
        (dleaf R.L (hat R.L x k)/1000))
        (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ b))
    (film : ∀ S : Set ℂ, IsOpen S → ∀ b : ℂ → ℂ,
      (∀ z∈S, enters (hat R.L x k) (b z)) → DifferentiableOn ℂ b S →
      HoloCorr S (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ ∘ b)) :
    (scalarPhysicalBranchJan02 A T kfun κ).Bon J q h D delay := by
  refine ⟨c,hp,e,fun i hi => A.pilot_pays _ hz
    (zero_le_one.trans (e x le_rfl).grade) hx hi,?_,film⟩
  intro b hb
  have hcap := cap b hb
  rw [← A.last.top] at hcap
  refine ⟨hcap,fun hreal => ?_⟩
  have he : b=(b.re:ℂ) := by apply Complex.ext <;> simp [hreal]
  rw [show (scalarPhysicalBranchJan02 A T kfun κ).start b=
    actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ b from rfl,he]
  exact actualScalarTopRealJan02 _ _ _ _ _

/-- Exact original common real solved branch; top equality must be proved
using scalar owner registration plus Roof.lamp, not supplied by an old
sharp launch. This is the precise remaining local scalar admission. -/
lemma scalarPhysicalRepJan02 (A : Spine W m k) (T : Month x 1 6 2 N0 V W)
    (kfun : ℝ→ℝ) (κ : ℝ)
    (top : ∀ β : ℝ, denZ
      (construct (T.a k) (V.L.path 0) K.top.clip (vanilla _) β
        (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ β).1 0)
      U (A.loom k) =ᵐ[city _] actualSmoothBareRawJan02 (U:=U) kfun κ β) :
    (scalarPhysicalBranchJan02 A T kfun κ).RepresentsPhysicalJan02 P kfun κ := by
  intro b hb
  rw [Branch.gram_top]
  change denZ (construct (T.a k) (V.L.path 0) K.top.clip (vanilla _) (b.read k).re
    (actualScalarTopStartJan02 (T.a k) K.top.clip kfun κ (b.read k)).1 0)
    U (A.loom k) =ᵐ[city _] _
  rw [hb.coeRe k le_rfl]
  exact top _
end YM.CF.Py.Rate

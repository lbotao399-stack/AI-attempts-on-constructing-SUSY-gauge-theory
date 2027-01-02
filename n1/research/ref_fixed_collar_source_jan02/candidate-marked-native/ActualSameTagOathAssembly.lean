import YM.CF.Oath.Reps
import YM.CF.Oath.Kinks
import YM.CF.Oath.Gloria

/-! Source candidate, not native-compiled. Complete the genuine ordered
same-Bool leg expansion at the existing Oath owner join. The original
mixed Oath.pict_r is not assumed to describe this component. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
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
open Tarn Cay Slate Esti Cour Hest Arena Reine Kennel Facet Broc Pec Push.SectorMeasure.Oriented
open Hom Vale Vale.Grace Next.Free Thera Nacre Dial Fock
open Tye Lich Stake Pail Pail.Dew
open Jet Plume Eire Eire.Dress Yaw PetalP Feu Feu.Corset Haro Prism

section FiniteAssembly
variable {ι α : Type*} [LinearOrder ι] [Fintype ι] [Fintype α]

/-- Complete ordered projected coefficient at a pair of output slots, with
one unmodified half factor in the outer exterior opening. -/
def pairEntry (A B : α → ι → ℂ) (K : α → α → ℂ) (i j : ι) : ℂ :=
  ∑ p : α, ∑ q : α, A p i * K p q * B q j

lemma pair_open (b : Bool) (A B : α → ι → ℂ) (K : α → α → ℂ) :
    (∑ p : α, ∑ q : α,
      ((1/2:ℂ)*K p q) •
        ((∑ i : ι, A p i • put (b,i)) * (∑ j : ι, B q j • put (b,j)))) =
    (∑ i : ι, ∑ j : ι,
      ((1/2:ℂ)*pairEntry A B K i j) •
        (put (b,i) * put (b,j))) := by
  classical
  calc
    _ = ∑ p : α, ∑ q : α, ∑ i : ι, ∑ j : ι,
        ((1/2:ℂ)*(A p i * K p q * B q j)) • (put (b,i)*put (b,j)) := by
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro q _
      simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.smul_sum,
        Algebra.smul_mul_assoc,Algebra.mul_smul_comm,smul_smul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      ring
    _ = ∑ i : ι, ∑ j : ι, ∑ p : α, ∑ q : α,
        ((1/2:ℂ)*(A p i * K p q * B q j)) • (put (b,i)*put (b,j)) := by
      simp_rw [Finset.sum_comm (s:=(univ:Finset α)) (t:=(univ:Finset ι))]
    _ = _ := by
      simp_rw [←Finset.sum_smul,←Finset.mul_sum,pairEntry]

end FiniteAssembly

section SameTypePath
open Matrix

/-- Literal fixed color pairing of the actual symmetric-square adjoint,
using the existing native fullM even though it is constant in u. -/
def Jc (u : Ket SU.Aux) : Op SU.Slot := SU.Pair.fullM u

lemma Jc_invariant (u : Ket SU.Aux) (g : SU.E) :
    (SU.matter g).val * Jc u * (SU.matter g).valᵀ = Jc u :=
  (SU.Pair.full_cong g u).symm

def turnTrue (J K : Op SU.Slot) := K * star J
def turnFalse (J K : Op SU.Slot) := J * K
def unturnTrue (J H : Op SU.Slot) := H * J
def unturnFalse (J H : Op SU.Slot) := star J * H

lemma true_turn_inverse (J K : Op SU.Slot) (h : star J * J = 1) :
    unturnTrue J (turnTrue J K) = K := by
  unfold unturnTrue turnTrue
  rw [mul_assoc,h,mul_one]
lemma false_turn_inverse (J K : Op SU.Slot) (h : star J * J = 1) :
    unturnFalse J (turnFalse J K) = K := by
  unfold unturnFalse turnFalse
  rw [←mul_assoc,h,one_mul]
lemma true_unturn_inverse (J H : Op SU.Slot) (h : J * star J = 1) :
    turnTrue J (unturnTrue J H) = H := by
  unfold unturnTrue turnTrue
  rw [mul_assoc,h,mul_one]
lemma false_unturn_inverse (J H : Op SU.Slot) (h : J * star J = 1) :
    turnFalse J (unturnFalse J H) = H := by
  unfold unturnFalse turnFalse
  rw [←mul_assoc,h,one_mul]

lemma right_pair_cancel (J V : Op SU.Slot)
    (hJ1 : star J * J=1) (hJ2 : J * star J=1)
    (hV : star V * V=1) (hJV : V*J*Vᵀ=J) :
    Vᵀ * star J = star J * star V := by
  calc
    _ = (star J * (star V * V) * J) * (Vᵀ * star J) := by
      rw [hV,mul_one,hJ1,one_mul]
    _ = star J * star V * (V * J * Vᵀ) * star J := by simp only [mul_assoc]
    _ = _ := by rw [hJV]; simp [mul_assoc,hJ2]

lemma left_pair_cancel (J U : Op SU.Slot)
    (hU : Uᵀ * U.map star=1) (hJU : U*J*Uᵀ=J) :
    J * U.map star = U * J := by
  rw [←hJU,mul_assoc (U*J),hU,mul_one]

lemma true_to_mixed (J U V K : Op SU.Slot)
    (hJ1 : star J * J=1) (hJ2 : J * star J=1)
    (hV : star V * V=1) (hJV : V*J*Vᵀ=J) :
    turnTrue J (U*K*Vᵀ) = U * turnTrue J K * star V := by
  unfold turnTrue
  simp only [mul_assoc]
  rw [right_pair_cancel J V hJ1 hJ2 hV hJV]

lemma false_to_mixed (J U V K : Op SU.Slot)
    (hU : Uᵀ * U.map star=1) (hJU : U*J*Uᵀ=J) :
    turnFalse J (U.map star*K*(V.map star)ᵀ) =
      U * turnFalse J K * star V := by
  have hV : (V.map star)ᵀ=star V := by ext i j; simp [Matrix.star_apply]
  unfold turnFalse
  rw [hV]
  simp only [←mul_assoc]
  rw [left_pair_cancel J U hU hJU]

variable {n : Side}

/-- Actual same-type transport by the original taxi on the converted
mixed matrix. The undo is essential: a same-tag matrix is not directly
a mixed coefficient even if it is flat. -/
def taxiSame (u : Ket SU.Aux) (b : Bool) (U : Pane n)
    (i j : Rock n) (K : Op SU.Slot) : Op SU.Slot :=
  if b then unturnTrue (Jc u) (Haro.taxi U i j (turnTrue (Jc u) K))
  else unturnFalse (Jc u) (Haro.taxi U i j (turnFalse (Jc u) K))

lemma right_pair_move (J V : Op SU.Slot) (hV : star V * V=1)
    (hJV : V*J*Vᵀ=J) :
    star V * J = J * Vᵀ := by
  calc
    _ = star V * (V*J*Vᵀ) := by rw [hJV]
    _ = (star V*V)*J*Vᵀ := by simp only [mul_assoc]
    _ = _ := by rw [hV,one_mul]

lemma left_pair_move (J U : Op SU.Slot)
    (hJ1 : star J*J=1) (hJ2 : J*star J=1)
    (hU : Uᵀ*U.map star=1) (hJU : U*J*Uᵀ=J) :
    star J * U = U.map star * star J := by
  calc
    _ = star J * U * (J*star J) := by rw [hJ2,mul_one]
    _ = star J * (U*J) * star J := by simp only [mul_assoc]
    _ = star J * (J*U.map star) * star J := by
      rw [left_pair_cancel J U hU hJU]
    _ = _ := by rw [←mul_assoc (star J),hJ1,one_mul]

lemma transposeUnitary (U : UNI SU.Slot) :
    U.valᵀ * U.val.map star = 1 := by
  have ht := congrArg Matrix.transpose U.property.1
  rw [Matrix.transpose_mul,Matrix.transpose_one] at ht
  have h : (star U.val)ᵀ=U.val.map star := by ext i j; simp [Matrix.star_apply]
  rw [h] at ht
  exact ht

lemma cc_star_trans (A : Op SU.Slot) : cc (star A)=Aᵀ := by
  unfold cc
  rw [star_star]
lemma cc_trans_star (A : Op SU.Slot) : (cc A)ᵀ=star A := by
  unfold cc
  rw [transpose_transpose]

lemma true_block_cov (G₁ G₂ H₁ H₂ : UNI SU.Slot) (A B K : Op SU.Slot) :
    star (G₁.val*A*star H₁.val) *
      (G₁.val*K*G₂.valᵀ) * cc (G₂.val*B*star H₂.val) =
    H₁.val * (star A*K*cc B) * H₂.valᵀ := by
  calc
    _ = H₁.val * star A * (star G₁.val*G₁.val) * K *
        (G₂.valᵀ*cc G₂.val) * cc B * H₂.valᵀ := by
      simp only [star_mul,star_star,cc_mul,cc_star_trans,mul_assoc]
    _ = _ := by
      have hg : G₂.valᵀ*cc G₂.val = 1 := transposeUnitary G₂
      rw [G₁.property.1,hg]
      simp only [mul_one,mul_assoc]

lemma false_block_cov (G₁ G₂ H₁ H₂ : UNI SU.Slot) (A B K : Op SU.Slot) :
    (G₁.val*A*star H₁.val)ᵀ *
      (cc G₁.val*K*(cc G₂.val)ᵀ) * (G₂.val*B*star H₂.val) =
    cc H₁.val * (Aᵀ*K*B) * star H₂.val := by
  calc
    _ = cc H₁.val * Aᵀ * (G₁.valᵀ*cc G₁.val) * K *
        (star G₂.val*G₂.val) * B * star H₂.val := by
      simp only [transpose_mul,cc_trans_star,mul_assoc] <;> rfl
    _ = _ := by
      have hg : G₁.valᵀ*cc G₁.val = 1 := transposeUnitary G₁
      rw [hg,G₂.property.1]
      simp only [mul_one,mul_assoc]

/-- Actual transported true/true flat matrix covariance, assuming the
converted flat coefficient satisfies the same constant-gauge commute
premise as native Haro.care. This is the correct premise to derive from
the charged local gauge witness, not mixed PressB.numberV. -/
lemma taxiSame_true_cov (u : Ket SU.Aux) (U : Pane n)
    (i j : Rock n) (K : Op SU.Slot)
    (hK : ∀ a:SU.E, Commute (turnTrue (Jc u) K) (Haro.mater a))
    (g : Seat n→SU.E) :
    taxiSame u true (Lattice.gauge g U) i j K =
      Haro.putX g i * taxiSame u true U i j K * (Haro.putX g j)ᵀ := by
  unfold taxiSame
  simp only [if_pos rfl]
  rw [Haro.care i j U _ hK g]
  unfold unturnTrue
  simp only [mul_assoc]
  rw [right_pair_move (Jc u) (Haro.putX g j)
    (SU.matter (g (node j.1))).property.1 (Jc_invariant u (g (node j.1)))]

lemma taxiSame_false_cov (u : Ket SU.Aux) (hu : ‖u‖=1) (U : Pane n)
    (i j : Rock n) (K : Op SU.Slot)
    (hK : ∀ a:SU.E, Commute (turnFalse (Jc u) K) (Haro.mater a))
    (g : Seat n→SU.E) :
    taxiSame u false (Lattice.gauge g U) i j K =
      (Haro.putX g i).map star * taxiSame u false U i j K *
        ((Haro.putX g j).map star)ᵀ := by
  unfold taxiSame
  simp only [Bool.false_eq_true,if_false]
  rw [Haro.care i j U _ hK g]
  unfold unturnFalse
  have hj : ((Haro.putX g j).map star)ᵀ=star (Haro.putX g j) := by
    ext a b
    simp [Matrix.star_apply]
  rw [hj]
  simp only [←mul_assoc]
  have hJ := (SU.Pair.full_laws u hu).2.2
  rw [left_pair_move (Jc u) (Haro.putX g i) hJ.1 hJ.2
    (transposeUnitary (SU.matter (g (node i.1)))) (Jc_invariant u (g (node i.1)))]

end SameTypePath

section NativeOwner
variable {N P B:Side} {S:StepData (Domain N B) (Domain P B)}
variable {G:Ratio (mid N B) (mid P B)} {t:ℝ}
variable (Tg:Rill.Arch G t) (W:Meter TailB G t) (ht:0<t) (kR:ℕ)
variable (b:Bool) (r s:Prism.Rock (mid P B))
variable (F:InkD (mid P B)) (U:Pane (mid P B))
variable (R₀:Eire.Ride S) (X Y:Support (Domain P B))

local notation "Fine" => Single (mid N B)
local notation "CM" => LeanV Fine

/-- Original owner join and original legM, with two equal Bool tags.
    The central coefficient is the actual signed portB on the input bank. -/
def lyTermSame : Track (Ride S) (FC CM) :=
  ∑ p:SU.Slot,∑ q:SU.Slot,
    Pi.single (R₀⊔mark_l S kR X⊔mark_l S kR Y)
      (((1/2:ℂ)*Prism.portB (F U).val (b,(r,p)) (b,(s,q))) •
        (Oath.legM Tg W ht b (r,p) X * Oath.legM Tg W ht b (s,q) Y))

/-- Actual barO includes precisely the particle conjugate or hole row.
    Do not conjugate the input paired coefficient. -/
def lyricSame (i j:Fine) : ℂ :=
  pairEntry
    (fun p x=>Oath.barO Tg W ht b (r,p) x X)
    (fun q y=>Oath.barO Tg W ht b (s,q) y Y)
    (fun p q=>Prism.portB (F U).val (b,(r,p)) (b,(s,q))) i j

def curbSame : Track (Ride S) (FC CM) :=
  Pi.single (R₀⊔mark_l S kR X⊔mark_l S kR Y)
    (∑ i:Fine,∑ j:Fine,
      ((1/2:ℂ)*lyricSame Tg W ht b r s F U X Y i j) •
        (put (b,i)*put (b,j)))

/-- Exact native Oath.Reps equal-tag extension. Owner labels are not
    discarded or permuted; the full ordered sum uses the same half. -/
lemma pictSame :
    lyTermSame Tg W ht kR b r s F U R₀ X Y =
      curbSame Tg W ht kR b r s F U R₀ X Y := by
  funext i
  unfold lyTermSame curbSame
  simp only [Finset.sum_apply,Pi.single_apply]
  split_ifs
  · unfold lyricSame Oath.legM
    exact pair_open b _ _ _
  · simp

/-- The same ordinary short and long support indices used by ancient.
    The corresponding flat-subtracted born term must use the transported
    same-type lyric, not the mixed dawnX. -/
def ancientSame (J:Finset (Support (Domain P B)×Support (Domain P B))) :
    Track (Ride S) (FC CM) :=
  ∑ A∈J, curbSame Tg W ht kR b r s F U R₀ A.1 A.2

lemma ancientSame_source (J:Finset (Support (Domain P B)×Support (Domain P B))) :
    ancientSame Tg W ht kR b r s F U R₀ J =
      ∑ A∈J, lyTermSame Tg W ht kR b r s F U R₀ A.1 A.2 := by
  unfold ancientSame
  exact Finset.sum_congr rfl (fun A _=> (pictSame Tg W ht kR b r s F U R₀ A.1 A.2).symm)

/-- Matrix at an output rock pair, formed directly from both actual barO
rows. Its color orientation is the one used by taxiSame. -/
def lyricSameMat (i j : Rock (mid N B)) : Op SU.Slot :=
  Matrix.of fun p q => lyricSame Tg W ht b r s F U X Y (i,p) (j,q)

lemma lyricSameMat_true (i j : Rock (mid N B)) :
    lyricSameMat Tg W ht true r s F U X Y i j =
      star (Haro.fyL G true W (bring ht Tg) X r i) *
        Prism.mileT r s true true (F U) *
        cc (Haro.fyL G true W (bring ht Tg) Y s j) := by
  ext p q
  unfold lyricSameMat lyricSame pairEntry
  simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.star_apply,
    Oath.barO,Scroll.cSignX,if_pos rfl,Haro.fyL,Prism.mileT]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  simp [cc,Matrix.star_apply] <;> ring

lemma lyricSameMat_false (i j : Rock (mid N B)) :
    lyricSameMat Tg W ht false r s F U X Y i j =
      (Haro.fyL G false W (bring ht Tg) X r i)ᵀ *
        Prism.mileT r s false false (F U) *
        Haro.fyL G false W (bring ht Tg) Y s j := by
  ext p q
  unfold lyricSameMat lyricSame pairEntry
  simp only [Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Oath.barO,Scroll.cSignX,Bool.false_eq_true,if_false,Haro.fyL,Prism.mileT]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

-- Neither of these exact gauge formulas uses Neutral. Both require the
-- original Suite guards of the actual support wings.
lemma lyricSameMat_true_cov (g : Seat (mid P B) → SU.E)
    (hg : F (Lattice.gauge g U) =
      paintR false false (tradew (mid P B) g) (F U))
    (C D : Toll (Iota G))
    (hX : Suite (badge _) (pinH G t true) (pinH G t false) X C (W (true,true) X))
    (hY : Suite (badge _) (pinH G t true) (pinH G t false) Y D (W (true,true) Y))
    (i j : Rock (mid N B)) :
    lyricSameMat (herb G g Tg) W ht true r s F (Lattice.gauge g U) X Y i j =
      Haro.putX (Peaks.scaleG G g) i *
        lyricSameMat Tg W ht true r s F U X Y i j *
        (Haro.putX (Peaks.scaleG G g) j)ᵀ := by
  let G₁ := SU.matter (g (node r.1))
  let G₂ := SU.matter (g (node s.1))
  let H₁ := SU.matter (Peaks.scaleG G g (node i.1))
  let H₂ := SU.matter (Peaks.scaleG G g (node j.1))
  let A := Haro.fyL G true W (bring ht Tg) X r i
  let B := Haro.fyL G true W (bring ht Tg) Y s j
  have hA : Haro.fyL G true W (bring ht (herb G g Tg)) X r i =
      G₁.val*A*star H₁.val := by
    have he := Haro.marchG G ht W g Tg true C X hX r i
    rw [←he,mul_assoc,H₁.property.2,mul_one]
  have hB : Haro.fyL G true W (bring ht (herb G g Tg)) Y s j =
      G₂.val*B*star H₂.val := by
    have he := Haro.marchG G ht W g Tg true D Y hY s j
    rw [←he,mul_assoc,H₂.property.2,mul_one]
  rw [lyricSameMat_true,lyricSameMat_true,hA,hB,hg,Prism.iceB]
  exact true_block_cov G₁ G₂ H₁ H₂ A B (Prism.mileT r s true true (F U))

lemma lyricSameMat_false_cov (g : Seat (mid P B) → SU.E)
    (hg : F (Lattice.gauge g U) =
      paintR false false (tradew (mid P B) g) (F U))
    (C D : Toll (Iota G))
    (hX : Suite (badge _) (pinH G t true) (pinH G t false) X C (W (true,false) X))
    (hY : Suite (badge _) (pinH G t true) (pinH G t false) Y D (W (true,false) Y))
    (i j : Rock (mid N B)) :
    lyricSameMat (herb G g Tg) W ht false r s F (Lattice.gauge g U) X Y i j =
      cc (Haro.putX (Peaks.scaleG G g) i) *
        lyricSameMat Tg W ht false r s F U X Y i j *
        star (Haro.putX (Peaks.scaleG G g) j) := by
  let G₁ := SU.matter (g (node r.1))
  let G₂ := SU.matter (g (node s.1))
  let H₁ := SU.matter (Peaks.scaleG G g (node i.1))
  let H₂ := SU.matter (Peaks.scaleG G g (node j.1))
  let A := Haro.fyL G false W (bring ht Tg) X r i
  let B := Haro.fyL G false W (bring ht Tg) Y s j
  have hA : Haro.fyL G false W (bring ht (herb G g Tg)) X r i =
      G₁.val*A*star H₁.val := by
    have he := Haro.marchG G ht W g Tg false C X hX r i
    rw [←he,mul_assoc,H₁.property.2,mul_one]
  have hB : Haro.fyL G false W (bring ht (herb G g Tg)) Y s j =
      G₂.val*B*star H₂.val := by
    have he := Haro.marchG G ht W g Tg false D Y hY s j
    rw [←he,mul_assoc,H₂.property.2,mul_one]
  rw [lyricSameMat_false,lyricSameMat_false,hA,hB,hg,Prism.iceB]
  exact false_block_cov G₁ G₂ H₁ H₂ A B (Prism.mileT r s false false (F U))

/-- An invariant flat true-type coefficient becomes an actual mixed
commuting coefficient under the fixed color pairing. -/
lemma sameFlatTrue_commute (u : Ket SU.Aux) (hu : ‖u‖=1)
    (K : Op SU.Slot) (g:SU.E)
    (h : (SU.matter g).val*K*(SU.matter g).valᵀ=K) :
    Commute (turnTrue (Jc u) K) (Haro.mater g) := by
  let V := (SU.matter g).val
  have hJ := (SU.Pair.full_laws u hu).2.2
  have a := true_to_mixed (Jc u) V V K hJ.1 hJ.2
    (SU.matter g).property.1 (Jc_invariant u g)
  rw [h] at a
  change turnTrue (Jc u) K * V=V*turnTrue (Jc u) K
  calc
    _ = (V*turnTrue (Jc u) K*star V)*V := congrArg (· * V) a
    _ = _ := by rw [mul_assoc (V*turnTrue (Jc u) K),(SU.matter g).property.1,mul_one]

lemma sameFlatFalse_commute (u : Ket SU.Aux) (K : Op SU.Slot) (g:SU.E)
    (h : cc (SU.matter g).val*K*(cc (SU.matter g).val)ᵀ=K) :
    Commute (turnFalse (Jc u) K) (Haro.mater g) := by
  let V := (SU.matter g).val
  have a := false_to_mixed (Jc u) V V K
    (transposeUnitary (SU.matter g)) (Jc_invariant u g)
  rw [h] at a
  change turnFalse (Jc u) K * V=V*turnFalse (Jc u) K
  calc
    _ = (V*turnFalse (Jc u) K*star V)*V := congrArg (· * V) a
    _ = _ := by rw [mul_assoc (V*turnFalse (Jc u) K),(SU.matter g).property.1,mul_one]

/-- Literal charge-specific flat return on the exact original owner join.
The input flat matrix is transported with the actual color pairing, then
the same ordered half-sum reads its skew part. No same-tag scalar branch. -/
def bornSame (u : Ket SU.Aux) (U' : Pane (mid N B)) :
    Track (Ride S) (FC CM) :=
  Pi.single (R₀⊔mark_l S kR X⊔mark_l S kR Y)
    (∑ i:Rock (mid N B), ∑ j:Rock (mid N B),
      ∑ p:SU.Slot, ∑ q:SU.Slot,
        ((1/2:ℂ)*taxiSame u b U' i j
          (lyricSameMat Tg W ht b r s F 1 X Y i j) p q) •
          (put (b,(i,p))*put (b,(j,q))))

end NativeOwner
end YM.CF.Oath.SameTag

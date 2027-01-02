import ActualSameTagFlatMoment
import YM.CF.Haro.Tacit
/-! The equal-tag pair on the actual real translation matrix, not on the
mixed AxisB theorem. Native candidate, no replay yet. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Matrix Finset Fock Pastry Scree Prism Haro
open scoped BigOperators Matrix Classical
variable {I:Type*}[Fintype I][LinearOrder I]
def samePair (b:Bool)(F:ribbon I):Op I:=Matrix.of fun x y=>portB F.val (b,x) (b,y)
lemma samePair_real (b:Bool)(U:UNI I)(h:∀ x y,star (U.val x y)=U.val x y)(F:ribbon I):
    samePair b (paintR false false U F)=twist U (samePair b F):=by
  ext x y
  unfold samePair
  simp only [Matrix.of_apply]
  rw [Prism.drawn]
  have hh(b₀:Bool)(x y:I)(b₁:Bool):
      (spice U false).val (b₀,x) (b₁,y)=if b₀=b₁ then U.val x y else 0:=by
    cases b₀ <;> cases b₁ <;> simp [spice,closeV,thread,jump_apply,ccU,h]
  simp only [hh,Fintype.sum_prod_type]
  rw [sum_eq_single b]
  swap
  · intro z _ hz
    simp [hz,Ne.symm hz]
  swap
  · simp
  simp only [if_pos rfl]
  simp_rw [sum_eq_single b]
  simp only [if_pos rfl,cSignX]
  rw [twist_formula,Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  congr 1
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  simp [Matrix.star_apply,h]
  ring
end YM.CF.Haro.Charged

namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open scoped Topology ContDiff BigOperators InnerProductSpace ComplexConjugate NNReal ENNReal Matrix Matrix.Norms.L2Operator Kronecker MatrixOrder Classical
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro
variable {n:Side}(F:Op (Single n))
/-- The exact signed translation identity alone; no mixed spin AxisB premise. -/
def SignedTranslation : Prop:=
  ∀ (x:Site n)(y:Cover),matPH F x (x+wrap n y)=Rush.wind x y • tapH F y
variable (h:SignedTranslation F)
include h
lemma giftSame : love n (cart n (loft F))= F :=by
 apply (love n).symm.injective; change (love n).symm ((love n) (cart n (loft F)))=(love n).symm F; rw [StarAlgEquiv.symm_apply_apply]; ext ⟨x,i⟩ ⟨y,j⟩; let d:=y-x; let t:= portY d; let Q(z:Cover):= wagon n (loft F) z (x,i) (y,j)
 change (∑' z,Q z)=_; have hv(z:Cover): z∉ t→Q z=0:=by
    intro p; unfold Q; rw [wagon_app]; split; swap; rfl
    next hx=> have hz:wrap n z=d:= eq_sub_of_add_eq' hx -- tune
              simp [loft,show z ∉ porchY n from fun h=>p (mem_filter.mpr ⟨h,hz⟩)]
 let u:= (love n).symm F; let W:= u (x,i) (y,j); have hz(z)(v:z∈t): Q z=(t.card:ℝ)⁻¹ • W:=by
    obtain ⟨he,g⟩:= mem_filter.mp v; unfold Q; rw [wagon_app,if_pos (show x+wrap _ z=y from by rw [g]; unfold d; abel),loft,if_pos he,g]; rw [Matrix.smul_apply]
    have h:=h x z; rw [show x+wrap _ z=y from by rw [g]; unfold d; abel] at h; rw [show W= Rush.wind x z • tapH F z i j from congrArg (fun w:Pal=>w i j) h]; exact (smul_comm (Rush.wind x z) ((t.card:ℝ)⁻¹) _)
 rw [tsum_eq_sum (s:=t) hv, sum_congr rfl hz,sum_const,show t.card • ((t.card:ℝ)⁻¹ • W)= (t.card:ℝ) • ((t.card:ℝ)⁻¹ • W) from (Nat.cast_smul_eq_nsmul ..).symm,smul_smul,mul_inv_cancel₀ (by exact_mod_cast (card_pos.mpr (port_p d)).ne'),one_smul]
lemma pavRSame (m:ℕ)(u v:Site n)(i:V'): rakeV F m (powerV u i)= rakeV F m (powerV v i):=by
 let L(b:Site n): Equiv.Perm (Single n):= ((Equiv.addLeft b).prodCongr (Equiv.refl (SpinIdx))).prodCongr (Equiv.refl _)
 unfold rakeV paidX
 conv_lhs=> rw [← Equiv.sum_comp (L u)]
 conv_rhs=> rw [← Equiv.sum_comp (L v)]
 apply sum_congr rfl; rintro ⟨⟨x,p⟩,j⟩ _; let s:=(p,j); let y:=lift x
 have hg(t:Site n): perk m (powerV t i) (powerV (t+x) s)=(1+(2*separation (0:Site n) x:ℕ):ℝ)^m:=by
    unfold perk; rw [show separation _ _=2*separation (0:Site n) x from ?_]; change separation (node t) (node (t+x))= _; unfold node; rw [separation_translate]; rw [Ratio.root_embed,Ratio.root_embed,emptio]; congr 1; have hx:=separation_translate (0:Site n) x t; simpa [add_comm] using hx
 have hp(t:Site n): F (powerV t i) (powerV (t+x) s)= Rush.wind t y * tapH F y i s:=by
    have hv:= h t y; rw [wrap_lift] at hv; exact Matrix.ext_iff.mpr hv i s -- tune
 change perk _ _ (powerV (u+x) s) * ‖F (powerV u i) (powerV (u+x) s)‖= perk _ _ (powerV (v+x) s)* ‖F _ (powerV (v+x) s)‖; rw [hp,hp,hg,hg]; simp [norm_mul,Rush.wind,fee_norm]
lemma daffSame {m:ℕ}(k:ℝ)(g: (∑ i:Single n,rakeV F m i)≤ Fintype.card (Site n)*k): ∀ i:Single n,rakeV F m i≤ k:=by
 rintro ⟨⟨b,i⟩,j⟩; apply le_of_mul_le_mul_left (LE.le.trans ?_ g) (by positivity)
 let A(v:Site n):= powerV v (i,j); rw [← show ∑ _i:Site n,rakeV F m (A b)=(Fintype.card (Site n):ℝ)*rakeV F m ((b,i),j) from (by simp only [sum_const,card_univ,nsmul_eq_mul]; rfl)]
 apply le_trans (b:=∑ i∈univ.image A,rakeV F m i) _ (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _=> sum_nonneg fun j _=> mul_nonneg (by unfold perk; positivity) (norm_nonneg _)); rw [sum_image (show Set.InjOn A _ from fun a _ c _ h=> congr_arg (fun y:Single n=>y.1.1) h)]; exact sum_le_sum fun a _=> (pavRSame F h m b a (i,j)).le
end YM.CF.Haro.Charged

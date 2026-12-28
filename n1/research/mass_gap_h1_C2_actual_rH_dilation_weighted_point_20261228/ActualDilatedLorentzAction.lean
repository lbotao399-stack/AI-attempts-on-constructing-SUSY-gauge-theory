import XuGap.ActualDilatedShell
import XuGap.ContinuumSector
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
theorem actualDilateMomentum_cont (r:ℝ):Continuous (actualDilateMomentum r):=by unfold actualDilateMomentum;fun_prop
theorem actualDilateMomentum_comp (r t:ℝ) (p:FourMomentum):
    actualDilateMomentum r (actualDilateMomentum t p)=actualDilateMomentum (r*t) p:=by
  apply Prod.ext
  · change r*(t*p.1)=(r*t)*p.1;ring
  · change r • (t • p.2)=(r*t) • p.2;rw [smul_smul]
theorem actualDilateMomentum_one (p:FourMomentum):actualDilateMomentum 1 p=p:=by cases p;simp [actualDilateMomentum]
theorem actualDilateMomentum_cancel {r:ℝ} (hr:0<r) (p:FourMomentum):
    actualDilateMomentum r (actualDilateMomentum r⁻¹ p)=p:=by
  rw [actualDilateMomentum_comp,mul_inv_cancel₀ hr.ne',actualDilateMomentum_one]
theorem actualDilateMomentum_cancel' {r:ℝ} (hr:0<r) (p:FourMomentum):
    actualDilateMomentum r⁻¹ (actualDilateMomentum r p)=p:=by
  rw [actualDilateMomentum_comp,inv_mul_cancel₀ hr.ne',actualDilateMomentum_one]
theorem actualDilateMomentum_rapidity (r:ℝ) (n:Spatial) (u:ℝ) (p:FourMomentum):
    actualDilateMomentum r (rapidityMap n u p)=rapidityMap n u (actualDilateMomentum r p):=by
  unfold actualDilateMomentum rapidityMap
  dsimp only
  rw [real_inner_smul_left]
  apply Prod.ext
  · dsimp;ring_nf
  · dsimp;rw [smul_add,smul_smul];congr 1;ring_nf
theorem actualDilateMomentum_spatialTurn (r:ℝ) (R:Spatial≃ₗᵢ[ℝ]Spatial) (p:FourMomentum):
    actualDilateMomentum r (spatialTurn R p)=spatialTurn R (actualDilateMomentum r p):=by
  unfold actualDilateMomentum spatialTurn
  rw [map_smul]
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Group L] [TopologicalSpace L]
 {S:JointSpectrum H} (A:LorentzAction S L) (r:ℝ) (hr:0<r)
def actualDilatedMomentumAction (a:L) (p:FourMomentum):FourMomentum:=
  actualDilateMomentum r (A.momentum a (actualDilateMomentum r⁻¹ p))
def actualDilatedMotion (a:L):SpectralMotion (actualDilatedSpectrum S r hr) (actualDilatedMomentumAction A r a) where
  W:=(A.motion a).W
  continuous:=(actualDilateMomentum_cont r).comp ((A.motion a).continuous.comp (actualDilateMomentum_cont r⁻¹))
  implement:=fun f hf v=>by
    change S.read (f∘actualDilateMomentum r) ((A.motion a).W v)=
      (A.motion a).W (S.read ((f∘actualDilatedMomentumAction A r a)∘actualDilateMomentum r) v)
    rw [(A.motion a).implement _ (actualDilateMomentum_bounded r hf)]
    have he:((f∘actualDilateMomentum r)∘A.momentum a)=((f∘actualDilatedMomentumAction A r a)∘actualDilateMomentum r):=by
      funext p
      simp only [Function.comp_apply,actualDilatedMomentumAction,actualDilateMomentum_cancel' hr]
    rw [he]
def actualDilatedLorentzAction:LorentzAction (actualDilatedSpectrum S r hr) L where
  momentum:=actualDilatedMomentumAction A r
  position:=A.position
  motion:=actualDilatedMotion A r hr
  continuous:=A.continuous
  one:=A.one
  product:=A.product
  dual:=fun a x p=>by
    unfold actualDilatedMomentumAction
    rw [actualDilatedWave,←actualDilated_split,←(A.position a).map_smul,A.dual,actualDilated_split,←actualDilatedWave,actualDilateMomentum_cancel hr]
  cone:=fun a p hp=>by
    let q:=actualDilateMomentum r⁻¹ p
    have hq:‖q.2‖≤q.1:=by unfold q actualDilateMomentum;dsimp;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)];gcongr
    have h:=A.cone a q hq
    change ‖r • (A.momentum a q).2‖≤r*(A.momentum a q).1
    rw [norm_smul,Real.norm_of_nonneg hr.le]
    gcongr
  mass:=fun a p=>by
    let q:=actualDilateMomentum r⁻¹ p
    have h:=A.mass a q
    have hq:actualDilateMomentum r q=p:=actualDilateMomentum_cancel hr p
    rw [←hq]
    change (r*(A.momentum a (actualDilateMomentum r⁻¹ (actualDilateMomentum r q))).1)^2-‖r • (A.momentum a (actualDilateMomentum r⁻¹ (actualDilateMomentum r q))).2‖^2=
      (r*q.1)^2-‖r • q.2‖^2
    rw [actualDilateMomentum_cancel' hr,norm_smul,norm_smul,Real.norm_of_nonneg hr.le]
    calc
      _ = r^2*((A.momentum a q).1^2-‖(A.momentum a q).2‖^2):=by ring
      _ = r^2*(q.1^2-‖q.2‖^2):=by rw [h]
      _ = _:=by ring
  unitMomentum:=fun p=>by unfold actualDilatedMomentumAction;rw [A.unitMomentum,actualDilateMomentum_cancel hr]
  productMomentum:=fun a b p=>by unfold actualDilatedMomentumAction;rw [A.productMomentum,actualDilateMomentum_cancel' hr]
  rotation:=fun R hR=>by
    obtain ⟨a,ha⟩:=A.rotation R hR
    refine ⟨a,?_⟩
    funext p
    unfold actualDilatedMomentumAction
    rw [ha,actualDilateMomentum_spatialTurn,actualDilateMomentum_cancel hr]
  boost:=fun n hn u hu=>by
    obtain ⟨a,ha⟩:=A.boost n hn u hu
    refine ⟨a,?_⟩
    funext p
    unfold actualDilatedMomentumAction
    rw [ha,actualDilateMomentum_rapidity,actualDilateMomentum_cancel hr]
  bounded:=fun a=>by
    obtain ⟨K,hK,h⟩:=A.bounded a
    refine ⟨K,hK,?_⟩
    intro p hp
    let q:=actualDilateMomentum r⁻¹ p
    have hq:‖q.2‖≤q.1:=by unfold q actualDilateMomentum;dsimp;rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le)];gcongr
    have h':=(h q hq)
    change r*(A.momentum a q).1≤K*p.1
    have hq':r*q.1=p.1:=by unfold q actualDilateMomentum;dsimp;rw [←mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
    rw [←hq']
    exact (mul_le_mul_of_nonneg_left h' hr.le).trans_eq (by ring)
theorem actualDilatedLorentz_rapidity (a:L) {n:Spatial} {u:ℝ}
    (h:A.momentum a=rapidityMap n u):
    (actualDilatedLorentzAction A r hr).momentum a=rapidityMap n u:=by
  funext p
  change actualDilateMomentum r (A.momentum a (actualDilateMomentum r⁻¹ p))=_
  rw [h,actualDilateMomentum_rapidity,actualDilateMomentum_cancel hr]
#print axioms XuGap.actualDilateMomentum_cont
#print axioms XuGap.actualDilateMomentum_comp
#print axioms XuGap.actualDilateMomentum_one
#print axioms XuGap.actualDilateMomentum_cancel
#print axioms XuGap.actualDilateMomentum_cancel'
#print axioms XuGap.actualDilateMomentum_rapidity
#print axioms XuGap.actualDilateMomentum_spatialTurn
#print axioms XuGap.actualDilatedMotion
#print axioms XuGap.actualDilatedLorentzAction
#print axioms XuGap.actualDilatedLorentz_rapidity
end XuGap

import XuGap.JointSpectrum
import XuGap.MomentumMesh
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace XuGap
def actualDilateMomentum (r:ℝ) (p:FourMomentum):FourMomentum:=(r*p.1,r • p.2)
theorem actualDilateMomentum_measurable (r:ℝ):Measurable (actualDilateMomentum r):=
  (continuous_const.mul continuous_fst |>.prodMk (continuous_const.smul continuous_snd)).measurable
theorem actualDilateMomentum_future {r:ℝ} (hr:0<r):
    actualDilateMomentum r ⁻¹' {p:FourMomentum|p.1<‖p.2‖}={p:FourMomentum|p.1<‖p.2‖}:=by
  ext p
  change r*p.1< ‖r • p.2‖ ↔ p.1<‖p.2‖
  rw [norm_smul,Real.norm_of_nonneg hr.le]
  exact mul_lt_mul_left hr
theorem actualDilateMomentum_bounded (r:ℝ) {f:FourMomentum→ℂ} (hf:BoundedSymbol f):
    BoundedSymbol (f∘actualDilateMomentum r):=by
  obtain ⟨hm,C,hC⟩:=hf
  exact ⟨hm.comp (actualDilateMomentum_measurable r),C,fun p=>hC _⟩
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
 (r:ℝ) (hr:0<r)
def actualDilatedSpectrum:JointSpectrum H where
  μ:=fun x=>Measure.map (actualDilateMomentum r) (S.μ x)
  finite:=fun x=>by letI:=S.finite x; infer_instance
  future:=fun x=>by
    rw [Measure.map_apply (actualDilateMomentum_measurable r) (measurableSet_lt measurable_fst measurable_snd.norm),
      actualDilateMomentum_future hr]
    exact S.future x
  read:=fun f=>S.read (f∘actualDilateMomentum r)
  one:=S.one
  zero:=S.zero
  scale:=fun z _ hf=>S.scale z (actualDilateMomentum_bounded r hf)
  sub:=fun hf hg=>S.sub (actualDilateMomentum_bounded r hf) (actualDilateMomentum_bounded r hg)
  mul:=fun hf hg=>S.mul (actualDilateMomentum_bounded r hf) (actualDilateMomentum_bounded r hg)
  starLaw:=fun hf x y=>S.starLaw (actualDilateMomentum_bounded r hf) x y
  cost:=fun hf C h=>S.cost (actualDilateMomentum_bounded r hf) C (fun p=>h _)
  measure:=fun hf x=>by
    rw [integral_map (actualDilateMomentum_measurable r).aemeasurable hf.1.aestronglyMeasurable]
    exact S.measure (actualDilateMomentum_bounded r hf) x
  square:=fun hf x=>by
    rw [integral_map (actualDilateMomentum_measurable r).aemeasurable (hf.1.norm.pow_const 2).aestronglyMeasurable]
    exact S.square (actualDilateMomentum_bounded r hf) x
theorem actualDilatedSpectrum_cut (e:ℝ):
    (actualDilatedSpectrum S r hr).cut e=S.cut (e/r):=by
  change S.read (energySymbol e∘actualDilateMomentum r)=S.read (energySymbol (e/r))
  congr 1
  funext p
  simp only [Function.comp_apply,energySymbol,actualDilateMomentum]
  have h:r*p.1≤e ↔ p.1≤e/r:=by
    constructor
    · intro h;exact (le_div_iff₀ hr).2 (by simpa only [mul_comm] using h)
    · intro h;simpa only [mul_comm] using (le_div_iff₀ hr).1 h
  simp only [h]
#print axioms XuGap.actualDilateMomentum_measurable
#print axioms XuGap.actualDilateMomentum_future
#print axioms XuGap.actualDilateMomentum_bounded
#print axioms XuGap.actualDilatedSpectrum
#print axioms XuGap.actualDilatedSpectrum_cut
end XuGap

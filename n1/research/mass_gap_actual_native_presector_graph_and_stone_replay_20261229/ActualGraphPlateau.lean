import XuGap.ActualReadSmoothGraph
import XuGap.RealCutoff
import XuGap.TimeShell

noncomputable section
open Filter Topology
namespace XuGap
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S:JointSpectrum H)

def actualGraphPlateau (K:ℝ) (p:FourMomentum):ℂ := timeCut (p.1/K)
theorem actualGraphPlateau_unit (K:ℝ) (p:FourMomentum):
    ‖actualGraphPlateau K p‖≤1:=by
  unfold actualGraphPlateau
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (timeCut.nonneg)]
  exact timeCut.le_one
theorem actualGraphPlateau_bounded (K:ℝ):BoundedSymbol (actualGraphPlateau K):=
  ⟨(Complex.continuous_ofReal.comp (timeCut.continuous.comp
    (continuous_fst.div_const K))).measurable,1,actualGraphPlateau_unit K⟩
theorem actualGraphPlateau_freq {K:ℝ} (hK:0<K) (p:FourMomentum):
    timeFreq (timeDilate timeLow K) p.1=actualGraphPlateau K p:=by
  rw [timeDilate_freq timeLow hK,timeLow_freq,actualGraphPlateau]
theorem actualGraphPlateau_cut {K:ℝ} (hK:0<K):
    S.cut (2*K)*S.read (actualGraphPlateau K)=S.read (actualGraphPlateau K):=by
  unfold JointSpectrum.cut
  rw [←S.mul (energySymbol_bounded _) (actualGraphPlateau_bounded K)]
  congr 1
  funext p
  by_cases hp:p.1≤2*K
  · simp [energySymbol,hp]
  · have hz:2≤|p.1/K|:=by
      rw [abs_of_nonneg (div_nonneg (by linarith) hK.le),le_div_iff₀ hK]
      linarith
    simp [energySymbol,hp,actualGraphPlateau,timeCut_zero hz]
theorem actualGraphPlateau_tendsto (p:FourMomentum):
    Tendsto (fun n:ℕ=>actualGraphPlateau ((n:ℝ)+1) p) atTop (𝓝 1):=by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |p.1|)] with n hn
  have hk:0<(n:ℝ)+1:=by positivity
  have hz:|p.1/((n:ℝ)+1)|≤1:=by
    rw [abs_div,abs_of_pos hk,div_le_iff₀ hk,one_mul]
    linarith
  simp [actualGraphPlateau,timeCut_one hz]
def actualGraphPlateauMap (n:ℕ):H→ₗ[ℂ] S.resolution.smooth:=
  (S.input (2*((n:ℝ)+1))).includeBand.comp (S.read (actualGraphPlateau ((n:ℝ)+1))).toLinearMap
theorem actualGraphPlateauMap_val (n:ℕ) (v:H):
    (actualGraphPlateauMap S n v:H)=S.read (actualGraphPlateau ((n:ℝ)+1)) v:=by
  change S.cut (2*((n:ℝ)+1)) (S.read (actualGraphPlateau ((n:ℝ)+1)) v)=_
  rw [←ContinuousLinearMap.mul_apply,actualGraphPlateau_cut S (by positivity)]
theorem actualGraphPlateauMap_bound (n m:ℕ) (v:H):
    S.resolution.pieces.p m (actualGraphPlateauMap S n v)≤
      (1+((⌊2*((n:ℝ)+1)⌋₊+1:ℕ):ℝ))^m*‖v‖:=by
  let E:=2*((n:ℝ)+1)
  let z:=S.read (actualGraphPlateau ((n:ℝ)+1)) v
  have hz:‖z‖≤‖v‖:=by
    simpa only [one_mul,z] using ((S.read (actualGraphPlateau ((n:ℝ)+1))).le_of_opNorm_le
      (S.cost (actualGraphPlateau_bounded _) 1 (actualGraphPlateau_unit _)) v)
  exact ((S.input E).bound m z).trans (mul_le_mul_of_nonneg_left hz (by positivity))
theorem actualGraphPlateauMap_approx (v:S.resolution.smooth) (m:ℕ):
    Tendsto (fun n=>S.resolution.pieces.p m (actualGraphPlateauMap S n v-v)) atTop (𝓝 0):=by
  have hOne:BoundedSymbol (fun _ :FourMomentum=>1):=⟨measurable_const,1,fun _=>norm_one.le⟩
  have h:=actualReadSmooth_graph_tendsto S
    (fun n=>actualGraphPlateau ((n:ℝ)+1)) (fun _=>1) (fun _=>actualGraphPlateau_bounded _)
    hOne (K:=2) (by norm_num) (fun n p=>(norm_sub_le _ _).trans (by
      rw [norm_one]
      linarith [actualGraphPlateau_unit ((n:ℝ)+1) p]))
    actualGraphPlateau_tendsto v m
  refine h.congr' (Eventually.of_forall fun n=>?_)
  have ha:actualReadSmooth S (actualGraphPlateau ((n:ℝ)+1)) (actualGraphPlateau_bounded _) v=
      actualGraphPlateauMap S n v:=by
    apply Subtype.ext
    rw [actualGraphPlateauMap_val]
    rfl
  have hb:actualReadSmooth S (fun _=>1) hOne v=v:=by
    apply Subtype.ext
    change S.read (fun _=>1) v=v
    rw [S.one,ContinuousLinearMap.one_apply]
  rw [ha,hb]
#print axioms XuGap.actualGraphPlateau_unit
#print axioms XuGap.actualGraphPlateau_bounded
#print axioms XuGap.actualGraphPlateau_freq
#print axioms XuGap.actualGraphPlateau_cut
#print axioms XuGap.actualGraphPlateau_tendsto
#print axioms XuGap.actualGraphPlateauMap_val
#print axioms XuGap.actualGraphPlateauMap_bound
#print axioms XuGap.actualGraphPlateauMap_approx
end XuGap

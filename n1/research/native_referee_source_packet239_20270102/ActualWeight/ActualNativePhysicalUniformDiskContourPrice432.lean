import ActualNativePhysicalCompressionUniformContourBudget432
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000

theorem actualNativeExpHalfNormCap432(z:ℂ)(Z:ℝ)(hZ:‖z‖≤Z):
    ‖Complex.exp (z/2)‖≤Real.exp (Z/2)∧‖Complex.exp (star z/2)‖≤Real.exp (Z/2):=by
  have h(z:ℂ)(hz:‖z‖≤Z):‖Complex.exp (z/2)‖≤Real.exp (Z/2):=by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hr:z.re≤Z:=(Complex.re_le_norm z).trans hz
    rw [Complex.div_re]
    simp
    linarith
  exact ⟨h z hZ,h (star z) (by simpa only [norm_star] using hZ)⟩

namespace ActualNativeJetTriple432
def LEall(a b:ActualNativeJetTriple432):Prop:=a.1≤b.1∧a.2.1≤b.2.1∧a.2.2≤b.2.2
theorem leAll_refl(a:ActualNativeJetTriple432):a.LEall a:=⟨le_rfl,le_rfl,le_rfl⟩
theorem leAll_add {a b c d:ActualNativeJetTriple432}(h:a.LEall b)(k:c.LEall d):
    (a.add c).LEall (b.add d):=⟨add_le_add h.1 k.1,add_le_add h.2.1 k.2.1,add_le_add h.2.2 k.2.2⟩
theorem leAll_mul {a b c d:ActualNativeJetTriple432}(h:a.LEall b)(k:c.LEall d):
    (a.mul c).LEall (b.mul d):=by
  obtain ⟨h0,h1,h2⟩:=h
  obtain ⟨k0,k1,k2⟩:=k
  dsimp [LEall,mul]
  refine ⟨?_,?_,?_⟩ <;> gcongr
theorem leAll_scaleNorm(a:ActualNativeJetTriple432)(z w:ℂ)(h:‖z‖≤‖w‖):
    (a.scale z).LEall (a.scale w):=
  ⟨mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _,mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _,mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _⟩
end ActualNativeJetTriple432

/-- Same literal compression Gram budget with both exp(z/2) and
exp(star z/2) replaced only by their demonstrated common real norm
majorant on the admitted spectral disk. All source triples unchanged. -/
def actualNativePhysicalGramUniformDiskBudget432(s p b h:ActualNativeJetTriple432)(Z:ℝ):ActualNativeJetTriple432:=
  let w:ℂ:=Real.exp (Z/2)
  let RF:=(ActualNativeJetTriple432.one.add (s.scale w)).mul b
  let RG:=(s.scale w).add ActualNativeJetTriple432.one
  let Hc:=ActualNativeJetTriple432.one.add (h.scale (-1))
  ((RF.mul p).mul RF).add ((RG.mul Hc).mul RG)
theorem actualNativePhysicalGramBudgetDiskLe432(s p b h:ActualNativeJetTriple432)(z:ℂ)(Z:ℝ)(hZ:‖z‖≤Z):
    (actualNativeColorGramJetBudget432 s p b h z).LEall (actualNativePhysicalGramUniformDiskBudget432 s p b h Z):=by
  let w:ℂ:=Real.exp (Z/2)
  have hw:‖w‖=Real.exp (Z/2):=by dsimp [w];rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  obtain ⟨hz,hzs⟩:=actualNativeExpHalfNormCap432 z Z hZ
  have hs:=ActualNativeJetTriple432.leAll_scaleNorm s (Complex.exp (z/2)) w (hw ▸ hz)
  have hss:=ActualNativeJetTriple432.leAll_scaleNorm s (Complex.exp (star z/2)) w (hw ▸ hzs)
  let hRF:=ActualNativeJetTriple432.leAll_mul (ActualNativeJetTriple432.leAll_add (ActualNativeJetTriple432.leAll_refl ActualNativeJetTriple432.one) hs) (ActualNativeJetTriple432.leAll_refl b)
  let hRFs:=ActualNativeJetTriple432.leAll_mul (ActualNativeJetTriple432.leAll_add (ActualNativeJetTriple432.leAll_refl ActualNativeJetTriple432.one) hss) (ActualNativeJetTriple432.leAll_refl b)
  let hRG:=ActualNativeJetTriple432.leAll_add hs (ActualNativeJetTriple432.leAll_refl ActualNativeJetTriple432.one)
  let hRGs:=ActualNativeJetTriple432.leAll_add hss (ActualNativeJetTriple432.leAll_refl ActualNativeJetTriple432.one)
  let hHc:=ActualNativeJetTriple432.leAll_refl (ActualNativeJetTriple432.one.add (h.scale (-1)))
  exact ActualNativeJetTriple432.leAll_add
    (ActualNativeJetTriple432.leAll_mul (ActualNativeJetTriple432.leAll_mul hRF (ActualNativeJetTriple432.leAll_refl p)) hRFs)
    (ActualNativeJetTriple432.leAll_mul (ActualNativeJetTriple432.leAll_mul hRG hHc) hRGs)

def actualNativePhysicalCompressionUniformDiskContourBudget432(st pt bt ht at':ActualNativeJetTriple432)(Z Zζ:ℝ):ActualNativeJetTriple432:=
  ((actualNativePhysicalGramUniformDiskBudget432 st pt bt ht Z).add (ENNReal.ofReal Zζ,0,0)).mul at'
theorem actualNativePhysicalCompressionUniformDiskContourBudgetLe432(st pt bt ht at':ActualNativeJetTriple432)(z:ℂ)(Z Zζ:ℝ)(hZ:‖z‖≤Z):
    (actualNativePhysicalCompressionUniformContourBudget432 st pt bt ht at' z Zζ).LEall
      (actualNativePhysicalCompressionUniformDiskContourBudget432 st pt bt ht at' Z Zζ):=
  ActualNativeJetTriple432.leAll_mul (ActualNativeJetTriple432.leAll_add
    (actualNativePhysicalGramBudgetDiskLe432 st pt bt ht z Z hZ)
    (ActualNativeJetTriple432.leAll_refl (ENNReal.ofReal Zζ,0,0))) (ActualNativeJetTriple432.leAll_refl at')
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeExpHalfNormCap432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalGramBudgetDiskLe432
#print axioms Step17Source.Occupied.Marked.actualNativePhysicalCompressionUniformDiskContourBudgetLe432

import ActualPaperNativeFrozenComplexPacket432
namespace Paper
open YM YM.CF YM.WilsonStartup YM.Lattice YM.RG YM.Wilson
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 500000
variable {G:Gauge}{n:Side}
/-- Literal stored-edge endpoint test in Skye.ends and Scree.openG, with
actual native gauge directions. No arbitrary choice of a germ direction. -/
def actualPaperNativeOpenG432(b:BudgetPoint)(I:Support n)(a:Directions G n):Directions G n:=
  fun e=>if Disjoint ({e.1,e.1+step e.2}:Support n) (halo (5*b.B) I) then a e else 0
/-- Every actual 2B component support lies inside the physical 5B frozen
halo from the original openG function. -/
theorem actualPaperNativeOpenGRegion432(b:BudgetPoint)(I:Support n):region b I⊆halo (5*b.B) I:=by
  intro z hz
  obtain ⟨x,hx,hz⟩:=Finset.mem_biUnion.mp hz
  have he:separation x z≤2*b.B:=(mem_pad ..).mp hz
  exact halo_spec.mpr ⟨x,hx,by omega⟩
theorem actualPaperNativeOpenGAgrees432(b:BudgetPoint)(I:Support n)(U:Config G n)(a:Directions G n):
    Agrees (region b I) (increment U (actualPaperNativeOpenG432 b I a)) U:=by
  intro e he hf
  have hd:¬Disjoint ({e.1,e.1+step e.2}:Support n) (halo (5*b.B) I):=fun hh=>
    Finset.disjoint_left.mp hh (Finset.mem_insert_self ..) (actualPaperNativeOpenGRegion432 b I he)
  simp [increment,actualPaperNativeOpenG432,hd]
/-- Exact open-direction frozen packet reentry for all real direction
values, not just a derivative at zero. Hence every positive mixed jet is
zero on this true local force payload. -/
theorem actualPaperNativeOpenGComplexConst432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(I:Support n)
    (h:Decent c b)(U:Config SU.group n)(a:Directions SU.group n):
    actualPaperNativeFrozenComplexPacket432 c b z r I (increment U (actualPaperNativeOpenG432 b I a))=
      actualPaperNativeFrozenComplexPacket432 c b z r I U:=
  actualPaperNativeFrozenComplexLocal432 c b z r I h _ _ (actualPaperNativeOpenGAgrees432 b I U a)
theorem actualPaperNativeOpenGRealConst432(c:Clip)(b:BudgetPoint)(β r:ℝ)(I:Support n)
    (h:Decent c b)(U:Config SU.group n)(a:Directions SU.group n):
    actualPaperNativeFrozenPacket432 c b β r I (increment U (actualPaperNativeOpenG432 b I a))=
      actualPaperNativeFrozenPacket432 c b β r I U:=
  actualPaperNativeFrozenPacketLocal432 c b β r I h _ _ (actualPaperNativeOpenGAgrees432 b I U a)
end
end Paper
#print axioms Paper.actualPaperNativeOpenGRegion432
#print axioms Paper.actualPaperNativeOpenGAgrees432
#print axioms Paper.actualPaperNativeOpenGComplexConst432
#print axioms Paper.actualPaperNativeOpenGRealConst432

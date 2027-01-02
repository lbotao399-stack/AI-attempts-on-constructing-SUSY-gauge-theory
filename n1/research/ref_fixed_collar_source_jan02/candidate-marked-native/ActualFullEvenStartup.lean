import YM.CF.Gully.Mold
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 22000
noncomputable section
/-! Candidate full even startup support lift, not strictly replayed. -/
namespace YM.CF.Gully
open Function Fock Filter Metric NormedSpace Lat Lattice Branch Cube Tenant MeasureTheory Phase Finset Mir Scroll Spire RP Str Petal Manifest Palot Stilo Dial Paige Vault Brace RG Push.AbsoluteSums Trees
open scoped Topology Classical BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
variable {m B L N:Side}
local notation "Λ" => CSide m B
local notation "ξ" => Domain m B
open Maize Gloss Floe Ave Phase.Sample Jet Pastry Drapes Gas
variable {r e U K A H:ℝ}{n:ℕ}
variable {s b c d Z C:ℝ} {p:1≤H}
open Maize Gloss Floe Ave Phase.Sample Jet Pastry Drapes Gas Scion Skye Ione Tulip Scree Hive

-- Ewe is a Dough, hence already even. No additional quarter-neutrality
-- or scalar-projection premise is justified for the actual auxiliary.
structure ChalkFull(e H:ℝ)(p:1 ≤ H)(U:ℝ)(n:ℕ)(S:Stamp m B)(F:Briar m B e→ Ewe m B)(v:ℝ):Prop where
 home:Token (PinK m B e H p) S F v (Grove (terr _))
 actsJ:Fo B e U n F H v
def HatFull(e H:ℝ)(p:1≤H)(U:ℝ)(n:ℕ)(F:Briar m B e→ Ewe m B)(s c:ℝ) := ∃ (T:Stamp m B→ Briar m B e→Ewe m B) (v:Stamp m B→ℝ),(∀ i, ChalkFull e H p U n i (T i) (v i))∧ (∀ i,hitE s v i ≤ c)∧∀ i,F i=∑ S:Stamp m B,T S i
lemma elevateFull {S:Acres m}{T:Briar m B e→ Ewe m B}{v:ℝ}
    (h:CoInk S e H p U n T v):
      ChalkFull e H p U n (spallA m B S) T v := by
  have hp:=h.home
  refine ⟨⟨hp.price,fun q=>spore.plus (hp.shape q),fun x=>?_,
    fun {x y} g=>hp.locality (fun i a b=>g i (leafB S a) (leafB S b)),
    hp.owns,hp.ct,hp.dress⟩,h.growth⟩
  change Flour (cairn m B (spallA m B S)) (T x).val
  have hF : Flour (brigade m B S) (T x).val := hp.gram x
  apply hF.lift
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,leafB S (mem_filter.mp hi).2⟩

lemma chalkFull_sum{Y:Type}[Fintype Y](X:Y→Stamp m B){T:Y→ Briar m B e→ Ewe m B}{v:Y→ℝ}(h:∀ i,ChalkFull e H p U n (X i) (T i) (v i)) (g:∀ i,hitE s (fun S=>∑ i∈dest X S,v i) i≤ c){F:Briar m B e→ Ewe m B}(u:∀ i,F i=∑ S:Y,T S i):HatFull e H p U n F s c:=by
 let Z(S:Stamp m B)(x:Briar m B e):= ∑ i∈dest X S,T i x; refine ⟨Z,_,fun S=>⟨Token.mass _ _ _ (fun i (u:i∈dest X S)=>((mem_filter.mp u).2: X i=S) ▸ (h i).home),?_⟩,g,fun i=>(u i).trans (lump ..)⟩;
 intro E _ _ _ f W p l x hx; simp only [Z,map_sum]; exact allows_sum (s:=dest X S) (fun i _=>(h i).actsJ E f W p l x hx)
lemma elevateFull_C {F:Briar m B e→Ewe m B} (h:coBooks e U H p n F s c)(u:0≤ s)(v:0≤c): HatFull e H p U n F (s/feeG B.val) (feeG 2*c):=by
 let f:=spallA m B; let r:= s/feeG B.val; have hy:0<feeG B.val:=by unfold feeG; positivity
 obtain ⟨T,w,q,l,e⟩:=h; apply chalkFull_sum f (fun i=>elevateFull (q i)) _ e; intro i; obtain ⟨y,g,Y⟩:= (spore (m:=m) (B:=B)).coverage i; apply le_trans _ (show ∑ j∈y,hitE s w j≤feeG 2*c from (sum_le_sum (fun i (_:i∈y)=>l i)).trans (by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right g v))
 rw [pay_conv]; unfold bill_X hitE hit0; simp_rw [sum_filter]; rw [sum_comm]; refine sum_le_sum fun T _=>?_
 have hp:= (q T).home.price; have ht(j:Index m):0 ≤ if j∈T then rent s T*w T else 0:=by split; exact mul_nonneg (rent_pos ..).le hp; rfl
 split_ifs with k
 · by_cases l:w T=0; · simp [l] -- tune rw
   have he:= (q T).home.shape l; obtain ⟨j,g,z⟩:=Y T he k; apply le_trans _ (single_le_sum (fun j _=>ht j) g); rw [if_pos z, mul_comm (w T)]; have hp':=way_p (m:=m) r (div_nonneg u hy.le) he (B:=B); rw [show r*feeG B.val=s from div_mul_cancel₀ _ hy.ne'] at hp'; exact mul_le_mul_of_nonneg_right hp' hp
 exact sum_nonneg (fun j _=>ht j)
structure InscribedFull (K:ℝ)(e:ℝ)(n:ℕ)(S:Stamp m B)(H:ℝ)(F:Briar m B e→ Cipher Λ)(w:ℝ):Prop where
 pos: 0 ≤ w
 grove: w ≠ 0 → Grove (terr _) S
 grammar(i:Briar m B e) : Flour (camp S) (F i).val
 gauge(i:Briar m B e)(x:Court m B) : F (routeS x i) = paintR false false (tradew Λ x) (F i)
 locality (i j:Briar m B e): Agrees S i.val j.val→ F i=F j
 continuous_T: Continuous F
 jets:∀ (E:Type)[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E](f:E→Briar m B e)(T:Set E), IsOpen T→ (∀ x∈T,TransK n (fun i=>(f i).val) x K)→∀ x∈T, Allows n (fun i=>dilF H (F (f i))) x w
lemma caveFull {T:Briar m B e→ Ewe m B}{S:Stamp m B}{v:ℝ}(h:ChalkFull e H p U n S T v): InscribedFull (m:=m) U e n S H (Marsh m B ∘ T) v:=by
 let X:=Marsh m B; have he:=h.home; refine ⟨he.price,he.shape,fun i=> ?_,fun i x=> ?_,fun i j v=>congrArg X (he.locality v), X.toLinearMap.continuous_of_finiteDimensional.comp he.ct,?_⟩
 · have hz:= cloud_i (ore_b (helix Λ)) (cairn m B S) (T i).val (he.gram i); apply hz.lift; intro x u; obtain ⟨t,y,hx⟩:=mem_map.mp u; subst x; have hy:carrier Λ t.2∈S:=(mem_filter.mp y).2; exact mem_filter.mpr ⟨mem_univ _,hy⟩
 · change X (T ((PinK m B e H p).pick x i))=_; rw [← he.dress]; exact lantern ..
 intro E _ _ _ f A o t x v'; simp only [Function.comp_apply]; simp_rw [Marsh,←dipV]; let V:Ewe m B→L[ℝ] Cipher Λ:=⟨X.toLinearMap,X.toLinearMap.continuous_of_finiteDimensional⟩
 rw [← one_mul v]; refine Allows.linear (F:= Ewe m B) (G:=Cipher Λ) V (h.actsJ E f A o t x v') ?_; apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro u; rw [one_mul]; exact railN (ore_b (helix Λ)) u.val
structure CerealFull (K:ℝ)(e:ℝ)(n:ℕ)(H:ℝ)(F:Briar m B e→ Cipher Λ)(a c:ℝ):Prop where
 seed :∃ (T:Stamp m B→ Briar m B e→Cipher Λ)(w:Stamp m B→ℝ),(∀ i:Stamp m B,InscribedFull K e n i H (T i) (w i))∧ (∀ i:Site ξ,hitE a w i ≤ c) ∧ ∀ x, F x=∑ i,T i x
lemma holdFull_C {F:Briar m B e→ Ewe m B}(h:HatFull e H p U n F a c) : CerealFull (m:=m) U e n H (Marsh m B ∘ F) a c:=by
 obtain ⟨T,w,h,p,g⟩:=h; refine ⟨_,w,fun i:Stamp m B=>caveFull (h i),p,fun x=>?_⟩; rw [Function.comp_apply,g,map_sum]; rfl
variable (s:Era m)
local notation "C" => netB m B s
variable {S:Stamp m B}
lemma barFull {F:Briar m B e→Cipher (CSide m B)}(h:InscribedFull U e n (linkQ s S) H F a)(t:Δt n K U): InscribedFull K e n S H (RainD s F) a:=by
 let c:=C; let r(x):= shotV (B:=B) (e:=e) s x; have hc:= (suit_Y c⁻¹).toLinearMap.continuous_of_finiteDimensional; have he(X:Stamp m B):actS c⁻¹ (actS c X)=X:=actG_l c X; let T:=linkQ s S
 refine ⟨h.pos,fun a=> he S ▸ grove_t _ _ (h.grove a),fun i=> he S ▸ (rich_F c⁻¹ _ _ (h.grammar (r i))),fun i x=>?_,fun i j t=> ?_,hc.comp (h.continuous_T.comp ?_),?_⟩
 · unfold RainD
   have hu: shotV s (routeS x i)=routeS ((polarT c.charge ∘ x) ∘ (castX c).anon Λ) (shotV s i):=by apply Subtype.ext; exact revG c i.val x
   rw [hu,h.gauge]
   exact gauge_E c x (F (shotV s i))
 · refine congrArg (fun x:Cipher Λ=>suit_Y c⁻¹ x) (h.locality (r i) (r j) (flashD c i.val j.val T ?_)); rwa [show T.map (boxA c).toEmbedding=S by ext; simp [T,linkQ,c,actS]] -- tune T.map function meta
 · change Continuous (fun x:Briar m B e=>shotV s x); apply Continuous.subtype_mk; exact (revM c).comp continuous_subtype_val
 intro E _ _ _ f V p k y l; simp_rw [RainD,wing_T]; let g:= r ∘ f; have hp:= h.jets E g V p (fun i l=> t E m B _ s f i (k i l)) y l; let Z:Cipher Λ →L[ℝ] Cipher Λ:=⟨(suit_Y c⁻¹).toLinearMap,hc⟩; rw [←one_mul a]; refine Allows.linear (F:=Cipher Λ) (G:=Cipher Λ) Z hp ?_; apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]; change ‖sings _ _ x.val‖ ≤ ‖x.val‖; exact (singN ..).le
lemma layerFull {F:Briar m B e→Cipher (CSide m B)} (S:Stamp m B)(z:ℝ)(h:InscribedFull U e n S H F a): InscribedFull U e n S H (fun i=>z • F i) (‖z‖*a):=by
 refine ⟨mul_nonneg (norm_nonneg _) h.pos,fun v=>h.grove (right_ne_zero_of_mul v),fun i=>  ?_,fun x t=>?_,fun x y t=>congrArg _ (h.locality x y t),(continuous_const (y:=z)).smul h.continuous_T,?_⟩
 · change z • F i ∈ Pastry.stretch _; apply Subalgebra.smul_mem; exact h.grammar i
 · rw [h.gauge,map_smul]
 intro E _ _ _ f V p q x t; simp only [map_smul]; exact ((h.jets E f V p q x t)).smul z
lemma stemFull{I:Type}[Fintype I]{A:I→ Briar m B e→ Cipher Λ}{x:I→ℝ}(p:∀ i,InscribedFull U e n S H (A i) (x i)): InscribedFull U e n S H (fun j=>∑ i,A i j) (∑ i,x i):=by
 refine ⟨sum_nonneg (fun i _=>(p i).pos),fun h=>?_ ,fun i=>?_,fun i t=>?_,fun i j v=>sum_congr rfl (fun z _=>(p z).locality i j v),continuous_finsetSum _ (fun i _=>(p i).continuous_T),?_⟩
 · obtain ⟨x,y,l⟩:= exists_ne_zero_of_sum_ne_zero h; exact (p x).grove l
 · apply (Pastry.stretch (camp S)).sum_mem (fun z _=>(p z).grammar i) -- tune
 · rw [map_sum]; exact sum_congr rfl fun x _=> (p x).gauge i t
 intro E _ _ _ f V p' q y h; simp_rw [map_sum]; exact allows_sum (fun i _=>(p i).jets E f V p' q y h)
private lemma scatFull (w:Stamp m B→ℝ)(x:Site ξ): hitE a w ((boxA C).symm x) = hitE a (fun i=>w (weQ s i)) x:=by
 unfold hitE hit0; rw [sum_filter,sum_filter]; conv_lhs => rw [←Equiv.sum_comp (weQ s)]
 apply sum_congr rfl; intro i _; simp [weQ,actS,rent]
structure PlotFull (K:ℝ)(n:ℕ)(H e:ℝ)(T:Briar m B e→ Cipher Λ)(a c:ℝ):Prop where
 seed :∃ (F:Oil (e:=e) m B) (w:Stamp m B→ℝ), (∀ i,InscribedFull K e n i H (F i) (w i)) ∧ (∀ i,hitE a w i ≤ c) ∧ (∀ i,T i=∑ S,F S i) ∧ ∀ i:Era m,∀ S x, F (linkQ i S) (shotV i x)=suit_Y (netB m B i) (F S x)
lemma yearFull {T:Briar m B e→ Cipher Λ}(h:CerealFull U e n H T a c)(t:Δt n K U)(g:plaza T): PlotFull K n H e T a c:=by
 obtain ⟨F,w,p,u,h'⟩:=h.seed; refine ⟨LaPY F,rain_X w,fun i=>layerFull i _ (stemFull (A:=fun s=>RainD s (F (weQ s i))) (x:=fun s=> w (weQ s i)) (fun s:Era m=> barFull s (p (weQ s i)) t)),fun i=>?_ ,gloom g h',fun i=>rot_E i F⟩ -- prop structure
 unfold rain_X hitE; simp_rw [mul_left_comm (rent ..),←mul_sum]; apply le_trans (b:= ‖rip m‖*(∑ _j:Era m,c))
 · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _); simp_rw [mul_sum] -- tune
   rw [sum_comm]; exact sum_le_sum (s:=univ) (g:=fun s:Era m=>c) fun s h=>le_trans (scatFull (a:=a) s w i).symm.le (u _)
 apply le_of_eq; simp only [sum_const,nsmul_eq_mul,card_univ]; rw [Real.norm_of_nonneg (by unfold rip; positivity : 0 ≤ rip m),← mul_assoc, show rip m*_=1 from inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
/-- Keep the original scalar source's actual coefficients and prices. -/
lemma oldPlot_full {F:Briar m B e→Cipher Λ}(h:PlotQ K n H e F a c):
    PlotFull K n H e F a c:=by
  obtain ⟨W,w,h,p,g,y⟩:=h.seed
  exact ⟨W,w,fun i=>⟨(h i).pos,(h i).grove,(h i).grammar,
    (h i).gauge,(h i).locality,(h i).continuous_T,(h i).jets⟩,p,g,y⟩

lemma fullPlot_drop {F:Briar m B e→Cipher Λ}
    (h:PlotFull K n H e F a c)(hba:b≤a):
    PlotFull K n H e F b c:=by
  obtain ⟨W,w,h,p,g,y⟩:=h.seed
  refine ⟨W,w,h,fun i=>?_,g,y⟩
  apply le_trans _ (p i)
  unfold hitE
  exact sum_le_sum (fun S _=>mul_le_mul_of_nonneg_right (rent_up hba S) (h S).pos)

lemma inscribedFull_add {F G:Briar m B e→Cipher Λ}
    (h:InscribedFull K e n S H F a)(k:InscribedFull K e n S H G c):
    InscribedFull K e n S H (fun x=>F x+G x) (a+c):=by
  refine ⟨add_nonneg h.pos k.pos,fun z=>?_,fun i=>(h.grammar i).add (k.grammar i),
    fun i g=> by rw [h.gauge,k.gauge,map_add],
    fun i j v=>congrArg₂ (·+·) (h.locality i j v) (k.locality i j v),
    h.continuous_T.add k.continuous_T,?_⟩
  · by_cases ha:a=0
    · exact k.grove (by simpa [ha] using z)
    exact h.grove ha
  intro E _ _ _ f V o t x hx
  simp only [map_add]
  exact (h.jets E f V o t x hx).add (k.jets E f V o t x hx)

lemma fullPlot_add {F G:Briar m B e→Cipher Λ}
    (h:PlotFull K n H e F a c)(k:PlotFull K n H e G a d):
    PlotFull K n H e (fun x=>F x+G x) a (c+d):=by
  obtain ⟨W,w,p,g,l,t⟩:=h.seed
  obtain ⟨Z,z,q,j,u,y⟩:=k.seed
  refine ⟨fun S x=>W S x+Z S x,fun S=>w S+z S,
    fun S=>inscribedFull_add (p S) (q S),fun i=>?_,
    fun x=>by rw [l,u,sum_add_distrib],
    fun s S x=>by rw [t,y,map_add]⟩
  unfold hitE
  simp only [mul_add,sum_add_distrib]
  exact add_le_add (g i) (j i)

/-- Full actual local producer to signed physical startup source. -/
theorem fullCoBooksPlot {F:Briar m B e→Ewe m B}
    (h:coBooks e U H p n F a c) (ha:0≤a) (hc:0≤c)
    (t:Δt n K U) (g:plaza (Marsh m B ∘ F)):
    PlotFull K n H e (Marsh m B ∘ F) (a/feeG B.val) (feeG 2*c) :=
  yearFull (holdFull_C (elevateFull_C h ha hc)) t g

end YM.CF.Gully

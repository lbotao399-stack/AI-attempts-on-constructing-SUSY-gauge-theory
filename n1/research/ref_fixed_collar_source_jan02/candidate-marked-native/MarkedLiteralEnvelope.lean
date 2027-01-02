import PhysicalFineNormalRead
import BranchReferenceMarkedRead
import YM.CF.Girt.Quay
import YM.CF.Pyx.Pull
set_option autoImplicit false
noncomputable section
namespace Paper.MarkedLiteralEnvelope
open YM.CF YM.CF.Fock YM.CF.Scree YM.CF.Skye YM.CF.SU YM.CF.Tulip YM.CF.Window YM.CF.Girt
open Matrix Complex Finset MeasureTheory
open scoped Topology Matrix Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
variable {N : ℕ+}

/-- Literal field coefficients are finite linear combinations of
fixed exterior elements with continuous scalar coefficient functions.
No topology on the entire Grassmann algebra is presumed. -/
abbrev Expansion (N : ℕ+) := List ((GaugeField (N*2)→ℂ)×Grassmann N)
def expanded (L : Expansion N) (U : GaugeField (N*2)) : Grassmann N :=
  (L.map (fun t=>t.1 U • t.2)).sum
def Expands (F : GaugeField (N*2)→Grassmann N) : Prop :=
  ∃ L : Expansion N,(∀ a∈L,Continuous a.1) ∧ ∀ U,F U=expanded L U

lemma expands_const (F : Grassmann N) : Expands (fun _=>F) := by
  exact ⟨[(fun _=>1,F)],by simp [continuous_const],by simp [expanded]⟩
lemma expands_smul {c : GaugeField (N*2)→ℂ} (hc : Continuous c)
    {F : GaugeField (N*2)→Grassmann N} (hF : Expands F) : Expands (fun U=>c U • F U) := by
  obtain ⟨L,hcL,hL⟩:=hF
  refine ⟨L.map (fun a=>(fun U=>c U*a.1 U,a.2)),?_,?_⟩
  · intro a ha;obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha;exact hc.mul (hcL b hb)
  · intro U;rw [hL U];unfold expanded; simp [List.map_map,Function.comp_def,smul_smul,List.smul_sum]
lemma expands_add {F G : GaugeField (N*2)→Grassmann N} (hF : Expands F) (hG : Expands G) :
    Expands (fun U=>F U+G U) := by
  obtain ⟨L,hcL,hL⟩:=hF;obtain ⟨K,hcK,hK⟩:=hG
  refine ⟨L++K,?_,?_⟩
  · intro t ht;exact (List.mem_append.mp ht).elim (hcL t) (hcK t)
  · intro U;rw [hL U,hK U];simp [expanded]
lemma expands_mul {F G : GaugeField (N*2)→Grassmann N} (hF : Expands F) (hG : Expands G) :
    Expands (fun U=>F U*G U) := by
  obtain ⟨L,hcL,hL⟩:=hF;obtain ⟨K,hcK,hK⟩:=hG
  refine ⟨L.flatMap (fun a=>K.map (fun b=>(fun U=>a.1 U*b.1 U,a.2*b.2))),?_,?_⟩
  · intro t ht
    obtain ⟨a,ha,ht⟩:=List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ht
    exact (hcL a ha).mul (hcK b hb)
  · intro U;rw [hL U,hK U];unfold expanded
    induction L with
    | nil=>simp
    | cons a L ih=>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,add_mul]
      rw [ih]
      congr 1
      induction K with
      | nil=>simp
      | cons b K ih=>simp only [List.map_cons,List.map_map,Function.comp_def,List.sum_cons,mul_add,
          smul_mul_smul_comm];rw [ih]
lemma expands_sum {ι : Type*} (s : Finset ι) (F : ι→GaugeField (N*2)→Grassmann N)
    (h : ∀ i∈s,Expands (F i)) : Expands (fun U=>∑ i∈s,F i U) := by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (expands_const (N:=N) 0)
  | insert i s hi ih=>simpa only [sum_insert hi] using expands_add (h i (mem_insert_self ..))
      (ih (fun j hj=>h j (mem_insert_of_mem hj)))

lemma field_expands (x : Lattice N) (l : Field) : Expands (fun U=>latticeField x U l) := by
  cases l with
  | bilinear u=>exact expands_const _
  | strength ρ σ α=>
    change Expands (fun U=>∑ a,fieldStrength U x ρ σ a • gluino (x,α,a))
    exact expands_sum _ _ (fun a _=>expands_smul (LiteralMarksTame.strength_cont x ρ σ a) (expands_const _))
lemma renormalized_expands (Z : Matrix Field Field ℂ) (x : Lattice N) (l : Field) :
    Expands (fun U=>∑ g,Z l g • latticeField x U g) :=
  expands_sum _ _ (fun a _=>expands_smul continuous_const (field_expands x a))
lemma ordered_expands (Z : Matrix Field Field ℂ) (w : List (Lattice N×Field)) :
    Expands (fun U=>(w.map fun q=>∑ g,Z q.2 g • latticeField q.1 U g).prod) := by
  induction w with
  | nil=>simpa using (expands_const (N:=N) 1)
  | cons q w ih=>
    simp only [List.map_cons,List.prod_cons]
    exact expands_mul (renormalized_expands Z q.1 q.2) ih

/-- A finite-dimensional coefficient expansion gives actual continuity
of each FC-valued finite linear marked read, without declaring a
Grassmann C*-norm or treating the normal map as an algebra map. -/
lemma map_expansion_cont {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Grassmann N→ₗ[ℂ] E) {F : GaugeField (N*2)→Grassmann N} (hF : Expands F) :
    Continuous (fun U=>A (F U)) := by
  obtain ⟨L,hL,he⟩:=hF
  simp_rw [he]
  unfold expanded
  simp only [map_list_sum,List.map_map,Function.comp_def,map_smul]
  induction L with
  | nil=>simp [continuous_const]
  | cons t L ih=>
    simp only [List.map_cons,List.sum_cons]
    exact (hL t List.mem_cons_self |>.smul continuous_const).add
      (ih (fun s hs=>hL s (List.mem_cons_of_mem _ hs)))

/-- Gauge-only native Fine evaluation. Fixed exact phase, color and
seam maps are built into this same linear map. -/
def evaluation (F : GaugeField (N*2)→Grassmann N) : YM.CF.Window.Evaluation N :=
  fun U=>PhysicalFineNormalRead.fineMark N (F (fun i=>ofE (U i)))
lemma evaluation_cont {F : GaugeField (N*2)→Grassmann N} (hF : Expands F) :
    Continuous (evaluation F) := by
  exact (map_expansion_cont (PhysicalFineNormalRead.fineLinear N) hF).comp
    (continuous_pi fun i=>gaugeEquiv_symm_cont.comp (continuous_apply i))

/-- Native start and marked injection both have their own full-field
Envelope. The latter is derived from bounded continuous coefficients
on compact raw links and the original state Envelope. The finite
reference vacuum read is not divided out here. -/
def injectMark (F : GaugeField (N*2)→Grassmann N) (ρ : Orbit N→Phys N) : Orbit N→Phys N :=
  fun y=>acts (evaluation F y.1) (ρ y)
lemma injected_envelope (F : GaugeField (N*2)→Grassmann N) (hF : Expands F)
    (ρ : Orbit N→Phys N) (hρ : RG.Envelope ρ) : RG.Envelope (injectMark F ρ) := by
  let A:=evaluation F
  have hA : RG.Envelope (fun y:Orbit N=>A y.1) :=
    Girt.refill A (evaluation_cont hF) Prod.fst measurable_fst
  exact Girt.kitE (fun y:Orbit N=>A y.1) ρ (fun (v:FC (Single N)) (x:Phys N)=>acts v x)
    (by exact Continuous.clm_apply (acts_cont.comp continuous_fst) continuous_snd) hA hρ

lemma inject_read_all (hn : 1<N.val) (F : GaugeField (N*2)→Grassmann N)
    (ρ : Orbit N→Phys N) (y : Orbit N) :
      beamZ N (injectMark F ρ y) = FixedLiteralMark.read N (F (CityLiteralRead.literalize y)) (ρ y) :=
  (PhysicalFineNormalRead.read_fine_all_state N hn _ _).symm

end Paper.MarkedLiteralEnvelope

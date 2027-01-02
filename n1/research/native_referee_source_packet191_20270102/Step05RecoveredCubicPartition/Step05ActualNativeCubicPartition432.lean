import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Tactic

/-! Recovery source-only reconstruction of the missing elementary
ordered-partition donor. Same theorem statements inferred from exact
archived CubicStationaryComposition and QuadraticGaugeOrbit clients.
Not the lost byte-identical source, and no native replay yet. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OrderedFinpartition
open scoped BigOperators

theorem rawTopNativePartitionPartMass432{n:ℕ}(p:OrderedFinpartition n):
    (∑i:Fin p.length,p.partSize i)=n:=by
  simpa [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr p.equivSigma

theorem rawTopNativeCubicPartitionAtomic432(p:OrderedFinpartition 3)(h:p.length=3):
    p=OrderedFinpartition.atomic 3:=by
  rcases p with ⟨l,s,hs,emb,hem,hmono,hdis,hcov⟩
  change l=3 at h
  subst l
  have hm:∑i:Fin 3,s i=3:=rawTopNativePartitionPartMass432 ⟨3,s,hs,emb,hem,hmono,hdis,hcov⟩
  rw [Fin.sum_univ_three] at hm
  have h0:=hs 0
  have h1:=hs 1
  have h2:=hs 2
  have ha:s 0=1:=by omega
  have hb:s 1=1:=by omega
  have hc:s 2=1:=by omega
  have he:s=fun _=>1:=by funext i;fin_cases i <;> first | exact ha | exact hb | exact hc
  subst s
  have h01:emb 0 0<emb 1 0:=by simpa using hmono (show (0:Fin 3)<1 by decide)
  have h12:emb 1 0<emb 2 0:=by simpa using hmono (show (1:Fin 3)<2 by decide)
  have h01':(emb 0 0).val<(emb 1 0).val:=h01
  have h12':(emb 1 0).val<(emb 2 0).val:=h12
  have h2':(emb 2 0).val<3:=(emb 2 0).isLt
  have h0:emb 0 0=0:=by apply Fin.ext;change (emb 0 0).val=0;omega
  have h1:emb 1 0=1:=by apply Fin.ext;change (emb 1 0).val=1;omega
  have h2:emb 2 0=2:=by apply Fin.ext;change (emb 2 0).val=2;omega
  have hE:emb=fun i _=>i:=by
    funext i j
    have hj:j=0:=Subsingleton.elim _ _
    subst j
    fin_cases i <;> first | exact h0 | exact h1 | exact h2
  subst emb
  rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePartitionPartMass432
#print axioms Step17Source.Occupied.Marked.rawTopNativeCubicPartitionAtomic432

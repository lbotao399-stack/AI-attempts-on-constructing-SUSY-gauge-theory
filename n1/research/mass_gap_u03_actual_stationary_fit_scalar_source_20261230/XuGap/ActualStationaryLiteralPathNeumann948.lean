import XuGap.ActualStationaryLiteralPathFamily948
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-! Original Curvature(5),(6) complete support Neumann roster.
The zeroth inverse retains every path label of the seed and every
ordered residual factor. A degree-zero term still has actual reads.
Absolute row/column cost remains at one positive length rate. -/
noncomputable section
namespace XuGap.ActualStationaryLiteralPathNeumann948
open scoped BigOperators Matrix
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryLiteralPathFamily948
open XuGap.NativeStationaryInheritanceWeight947
variable {X M S L K:Type} [Fintype X] [DecidableEq X] [DecidableEq S]

def ident : LiteralPath X M Unit S 0 where
  source:=⟨fun x y _=>if x=y then 1 else 0,fun _ _ _=>[],fun _ _ _=>rfl⟩
  reads _ _ _:=∅
  len _ _ _:=0
  nonneg _ _ _:=le_rfl

omit [DecidableEq S] in
theorem ident_budget (a:ℝ):bound (ident (X:=X) (M:=M) (S:=S)) a 1:=by
  have hnorm (x y:X): ‖(if x=y then (1:ℂ) else 0)‖=(if x=y then (1:ℝ) else 0):=by
    split_ifs <;> simp
  refine ⟨fun _ _=>hasSum_fintype _ |>.summable,?_,?_⟩
  · intro x
    simp [cost,ident,rootedWeight,tsum_fintype,hnorm,eq_comm]
  · intro y
    simp [cost,ident,rootedWeight,tsum_fintype,hnorm,eq_comm]

def PowLabel (X L:Type):ℕ→Type
 | 0=>Unit
 | n+1=>X×(PowLabel X L n×L)

def pow (E:LiteralPath X M L S 0):(n:ℕ)→LiteralPath X M (PowLabel X L n) S 0
 | 0=>ident
 | n+1=>concat (pow E n) E

theorem power_budget (E:LiteralPath X M L S 0) (a ρ:ℝ) (hρ:0≤ρ) (hE:bound E a ρ) (n:ℕ):
    bound (pow E n) a (ρ^n):=by
  induction n with
  | zero=>simpa [pow] using (ident_budget (X:=X) (M:=M) (S:=S) a)
  | succ n ih=>
    rw [pow,pow_succ]
    exact concat_budget (pow E n) E a (ρ^n) ρ (pow_nonneg hρ _) hρ ih hE

def joinedLabel (X K L:Type) (n:ℕ):Type:=X×(K×PowLabel X L n)
def neumannTerm (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0) (n:ℕ):
    LiteralPath X M (joinedLabel X K L n) S 0:=concat Seed (pow E n)

theorem term_budget (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (hC:0≤C) (hρ:0≤ρ) (hSeed:bound Seed a C) (hE:bound E a ρ) (n:ℕ):
    bound (neumannTerm Seed E n) a (C*ρ^n):=
  concat_budget Seed (pow E n) a C _ hC (pow_nonneg hρ _) hSeed (power_budget E a ρ hρ hE n)

def sumPaths {Λ:ℕ→Type} {k:ℕ} (F:∀ n,LiteralPath X M (Λ n) S k):
    LiteralPath X M (Σ n,Λ n) S k where
  source:=⟨fun x y t=>(F t.1).source.coefficient x y t.2,
    fun x y t=>(F t.1).source.marks x y t.2,fun x y t=>(F t.1).source.degree x y t.2⟩
  reads x y t:=(F t.1).reads x y t.2
  len x y t:=(F t.1).len x y t.2
  nonneg x y t:=(F t.1).nonneg x y t.2

omit [DecidableEq X] [DecidableEq S] in
theorem sum_budget {Λ:ℕ→Type} {k:ℕ} (F:∀ n,LiteralPath X M (Λ n) S k)
    (a:ℝ) (C:ℕ→ℝ) (hC:Summable C) (hF:∀n,bound (F n) a (C n)):
    bound (sumPaths F) a (∑'n,C n):=by
  classical
  let e(n:ℕ)(x y:X):ℝ:=∑'l,cost (F n) a x y l
  have hn(n:ℕ)(x y:X):0≤e n x y:=tsum_nonneg (fun l=>cost_nonneg (F n) a x y l)
  have he(n:ℕ)(x y:X):e n x y≤C n:=
    (Finset.single_le_sum (fun z _=>hn n x z) (Finset.mem_univ y)).trans ((hF n).2.1 x)
  have hsum(x y:X):Summable (fun n=>e n x y):=
    Summable.of_nonneg_of_le (fun n=>hn n x y) (fun n=>he n x y) hC
  have hs(x y:X):Summable (cost (sumPaths F) a x y):=
    (summable_sigma_of_nonneg (fun t=>cost_nonneg (sumPaths F) a x y t)).mpr
      ⟨fun n=>(hF n).1 x y,hsum x y⟩
  have hread(x y:X):(∑'t,cost (sumPaths F) a x y t)=∑'n,e n x y:=(hs x y).tsum_sigma
  refine ⟨hs,?_,?_⟩
  · intro x
    simp_rw [hread]
    rw [←Summable.tsum_finsetSum (fun y _=>hsum x y)]
    exact (summable_sum (fun y _=>hsum x y)).tsum_le_tsum (fun n=>(hF n).2.1 x) hC
  · intro y
    simp_rw [hread]
    rw [←Summable.tsum_finsetSum (fun x _=>hsum x y)]
    exact (summable_sum (fun x _=>hsum x y)).tsum_le_tsum (fun n=>(hF n).2.2 y) hC

def neumannPaths (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0):
    LiteralPath X M (Σ n,joinedLabel X K L n) S 0:=sumPaths (neumannTerm Seed E)

theorem actual_neumann_budget (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ):
    bound (neumannPaths Seed E) a (C/(1-ρ)):=by
  have h:Summable (fun n:ℕ=>ρ^n):=summable_geometric_of_lt_one hρ hρ1
  have H:=sum_budget (neumannTerm Seed E) a (fun n=>C*ρ^n) (h.mul_left C)
    (fun n=>term_budget Seed E a C ρ hC hρ hSeed hE n)
  simpa only [neumannPaths,tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1,div_eq_mul_inv] using H

end XuGap.ActualStationaryLiteralPathNeumann948
end
#print axioms XuGap.ActualStationaryLiteralPathNeumann948.ident_budget
#print axioms XuGap.ActualStationaryLiteralPathNeumann948.power_budget
#print axioms XuGap.ActualStationaryLiteralPathNeumann948.term_budget
#print axioms XuGap.ActualStationaryLiteralPathNeumann948.sum_budget
#print axioms XuGap.ActualStationaryLiteralPathNeumann948.actual_neumann_budget

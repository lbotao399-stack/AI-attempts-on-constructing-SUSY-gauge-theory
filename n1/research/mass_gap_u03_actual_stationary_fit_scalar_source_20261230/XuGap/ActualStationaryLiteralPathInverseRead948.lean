import XuGap.ActualStationaryLiteralPathNeumann948
import XuGap.ActualStationaryWeightedGramNeumann948

/-! Complete original Neumann path roster has the exact same
degree-zero Gram inverse read, before entering the uncollapsed
inverse Taylor packet. No fitted inverse or collapsed path support. -/
noncomputable section
namespace XuGap.ActualStationaryLiteralPathInverseRead948
open scoped Matrix BigOperators
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCountableMarkedEval948
open XuGap.ActualStationaryLiteralPathFamily948
open XuGap.ActualStationaryLiteralPathNeumann948
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryWeightedGramSeries948 (series)
open XuGap.ActualStationaryWeightedGramNeumann948 (residual_inverse)
variable {X M S L K:Type} [Fintype X] [DecidableEq X] [DecidableEq S]

omit [Fintype X] [DecidableEq X] [DecidableEq S] in
theorem zero_mark_read_le (A:LiteralPath X M L S 0) (a:ℝ) (ha:0≤a)
    (u:M→ℂ) (x y:X) (l:L):
    ‖eval u (A.source.coefficient x y l) (A.source.marks x y l)‖≤cost A a x y l:=by
  have he:A.source.marks x y l=[]:=List.length_eq_zero_iff.mp (A.source.degree x y l)
  have h1:1≤rootedWeight a (A.len x y l):=by
    simpa [rootedWeight] using rootedWeight_mono a 0 (A.len x y l) ha le_rfl (A.nonneg x y l)
  rw [he]
  simp only [eval,List.map_nil,List.prod_nil,mul_one,cost]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans_eq' (by rw [one_mul])

omit [DecidableEq X] [DecidableEq S] in
theorem bounded_abs_read (A:LiteralPath X M L S 0) (a C:ℝ) (ha:0≤a)
    (hA:bound A a C) (u:M→ℂ):A.source.absRead u:=by
  intro x y
  exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (zero_mark_read_le A a ha u x y) (hA.1 x y)

omit [DecidableEq X] [DecidableEq S] in
theorem bounded_read_entry (A:LiteralPath X M L S 0) (a C:ℝ) (ha:0≤a)
    (hA:bound A a C) (u:M→ℂ) (x y:X):‖A.source.read u x y‖≤C:=by
  classical
  have h:=bounded_abs_read A a C ha hA u x y
  calc
    _≤∑'l,‖eval u (A.source.coefficient x y l) (A.source.marks x y l)‖:=norm_tsum_le_tsum_norm h
    _≤∑'l,cost A a x y l:=h.tsum_le_tsum (zero_mark_read_le A a ha u x y) (hA.1 x y)
    _≤∑z,∑'l,cost A a x z l:=Finset.single_le_sum (f:=fun z:X=>∑'l,cost A a x z l)
      (fun z _=>tsum_nonneg (fun l=>cost_nonneg A a x z l)) (Finset.mem_univ y)
    _≤_:=hA.2.1 x

omit [Fintype X] [DecidableEq S] in
theorem ident_read (u:M→ℂ):(ident (X:=X) (M:=M) (S:=S)).source.read u=1:=by
  ext x y
  simp [ident,Family.read,eval,tsum_fintype,Matrix.one_apply]

theorem power_read (E:LiteralPath X M L S 0) (a ρ:ℝ) (ha:0≤a) (hρ:0≤ρ)
    (hE:bound E a ρ) (u:M→ℂ) (n:ℕ):
    (pow E n).source.read u=(E.source.read u)^n:=by
  induction n with
  | zero=>simpa [pow] using (ident_read (X:=X) (S:=S) u)
  | succ n ih=>
    have h1:=bounded_abs_read (pow E n) a _ ha (power_budget E a ρ hρ hE n) u
    have h2:=bounded_abs_read E a _ ha hE u
    have hp:=product_read (pow E n).source E.source u h1 h2
    change (product (pow E n).source E.source).read u=_
    rw [hp.2,ih,pow_succ]

theorem neumann_term_read (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hρ:0≤ρ) (hSeed:bound Seed a C) (hE:bound E a ρ)
    (u:M→ℂ) (n:ℕ):
    (neumannTerm Seed E n).source.read u=Seed.source.read u*(E.source.read u)^n:=by
  have h1:=bounded_abs_read Seed a C ha hSeed u
  have h2:=bounded_abs_read (pow E n) a _ ha (power_budget E a ρ hρ hE n) u
  have h:=product_read Seed.source (pow E n).source u h1 h2
  change (product Seed.source (pow E n).source).read u=_
  rw [h.2,power_read E a ρ ha hρ hE u n]

omit [DecidableEq X] [DecidableEq S] in
theorem sum_paths_read {Λ:ℕ→Type} (F:∀n,LiteralPath X M (Λ n) S 0)
    (a:ℝ) (ha:0≤a) (C:ℕ→ℝ) (hC:Summable C) (hF:∀n,bound (F n) a (C n))
    (u:M→ℂ) (x y:X):
    (sumPaths F).source.read u x y=∑'n,(F n).source.read u x y:=by
  have hs:=bounded_abs_read (sumPaths F) a _ ha (sum_budget F a C hC hF) u x y
  show (∑'t:Σ n,Λ n,eval u ((sumPaths F).source.coefficient x y t) ((sumPaths F).source.marks x y t))=_
  rw [hs.of_norm.tsum_sigma]
  rfl

theorem actual_neumann_read (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ) (u:M→ℂ):
    (neumannPaths Seed E).source.read u=Seed.source.read u*series (E.source.read u):=by
  have hgeom:=summable_geometric_of_lt_one hρ hρ1
  have hs(i j:X):Summable (fun n:ℕ=>‖((E.source.read u)^n) i j‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hgeom
    intro n
    rw [←power_read E a ρ ha hρ hE u n]
    exact bounded_read_entry (pow E n) a _ ha (power_budget E a ρ hρ hE n) u i j
  ext i j
  rw [neumannPaths,sum_paths_read _ a ha (fun n=>C*ρ^n) (hgeom.mul_left C)
    (fun n=>term_budget Seed E a C ρ hC hρ hSeed hE n) u i j]
  simp_rw [neumann_term_read Seed E a C ρ ha hρ hSeed hE u]
  rw [Matrix.mul_apply]
  change (∑'n,(Seed.source.read u*(E.source.read u)^n) i j)=∑k,Seed.source.read u i k*(∑'n,((E.source.read u)^n) k j)
  simp_rw [←tsum_mul_left]
  rw [←Summable.tsum_finsetSum (fun k _=>(hs k j).of_norm.mul_left (Seed.source.read u i k))]
  congr 1

theorem actual_same_inverse (Seed:LiteralPath X M K S 0) (E:LiteralPath X M L S 0)
    (a C ρ:ℝ) (ha:0≤a) (hC:0≤C) (hρ:0≤ρ) (hρ1:ρ<1)
    (hSeed:bound Seed a C) (hE:bound E a ρ) (u:M→ℂ) (Z:Matrix X X ℂ)
    (hZ:Z*Seed.source.read u=1-E.source.read u):
    Z*(neumannPaths Seed E).source.read u=1 ∧ (neumannPaths Seed E).source.read u*Z=1:=by
  have hgeom:=summable_geometric_of_lt_one hρ hρ1
  have hs(i j:X):Summable (fun n:ℕ=>‖((E.source.read u)^n) i j‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hgeom
    intro n
    rw [←power_read E a ρ ha hρ hE u n]
    exact bounded_read_entry (pow E n) a _ ha (power_budget E a ρ hρ hE n) u i j
  rw [actual_neumann_read Seed E a C ρ ha hC hρ hρ1 hSeed hE u]
  have hI:=residual_inverse Z (Seed.source.read u) (E.source.read u) hZ hs
  exact ⟨hI,Matrix.mul_eq_one_comm.mp hI⟩

end XuGap.ActualStationaryLiteralPathInverseRead948
end
#print axioms XuGap.ActualStationaryLiteralPathInverseRead948.bounded_abs_read
#print axioms XuGap.ActualStationaryLiteralPathInverseRead948.power_read
#print axioms XuGap.ActualStationaryLiteralPathInverseRead948.sum_paths_read
#print axioms XuGap.ActualStationaryLiteralPathInverseRead948.actual_neumann_read
#print axioms XuGap.ActualStationaryLiteralPathInverseRead948.actual_same_inverse

import ChargeLimit.BridgeWord
import ChargeLimit.WardCounted

/-! Compact words all of whose letters lie in a specified
closed ball. The radius stays fixed while the letters vary. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}

abbrev Sample (B : TestFamily) (n : ℕ) := List (Paper.Field × ↥(B.atRadius n))

instance sample_countable (B : TestFamily) (n : ℕ) : Countable (Sample B n) := by
  letI := (B.small n).to_subtype
  unfold Sample
  infer_instance

def readWord (B : TestFamily) (n : ℕ) (x : Sample B n) : Word :=
  x.map fun e => (e.1,e.2.val)

lemma sample_cover (B : TestFamily) (n : ℕ) (x : Sample B n) : Covers n (readWord B n x) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact B.inside n a.2.property

theorem extend_ball (B : TestFamily) (n : ℕ) (P : Word → Prop)
    (hc : ∀ (a b : Word) (d : Paper.Field), IsClosed {f : Test | P (a ++ (d,f)::b)})
    (h : ∀ x : Sample B n, P (readWord B n x)) (hl : Covers n l) : P l := by
  suffices hs : ∀ b, Covers n b → ∀ a : Sample B n, P (readWord B n a ++ b) from hs l hl []
  intro b
  induction b with
  | nil => intro _; simpa only [List.append_nil] using h
  | cons e b ih =>
    intro hb a
    rcases e with ⟨d,f⟩
    apply closure_minimal _ (hc (readWord B n a) b d) (B.dense n (hb _ (List.mem_cons_self ..)))
    intro g hg
    have he := ih (fun p hp => hb p (List.mem_cons_of_mem _ hp)) (a ++ [(d,⟨g,hg⟩)])
    unfold readWord at he
    erw [List.map_append,List.append_assoc] at he
    exact he

lemma grade_insertion (a b : Word) (d : Paper.Field) (f : Test) :
    Physical.grade (a ++ (d,f)::b) = Physical.grade (a ++ (d,0)::b) := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    rcases e with ⟨k,g⟩
    exact congrArg (xor (parity k)) ih

lemma word_path (W : SectorBase T) (a b : Word) (d : Paper.Field) :
    OperatorPath (fun f => product T (a ++ (d,f)::b)) := by
  intro v
  simp only [product_append,product,Module.End.mul_apply]
  exact (regular_field W d _).apply (product_adj (kinBase W) a)

lemma source_adj (K : Kinematics T) (c : conserved T z y) (o : Bool) (i : Fin 2) (m : ℕ) :
    ∃ L, Adj ((source K c o i).J standard m) L := by
  cases o
  · exact ⟨_,(current_adj K z y 3 (Fin.castAdd 2 i) (standard m)).symm⟩
  · exact ⟨_,current_adj K z y 3 (Fin.castAdd 2 i) (standard m)⟩

end ChargeLimit.Heat.Bridge

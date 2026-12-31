import ChargeLimit.WardEvaluation

/-! Use one explicit current radius around the entire word.
No insertion on the outside of a nested current is needed. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat.Bridge
open Physical Ordered GNS GNS.Realization
variable {T : QuantumTheory} {W : SectorBase T} {z y w : ℂ}
variable {l : Word} {o : Bool} {i : Fin 2} {n : ℕ}

def Covers (n : ℕ) (l : Word) := ∀ e ∈ l, e.2 ∈ supported n

lemma cover (h : CompactWord l) : ∃ n, Covers n l := by
  induction l with
  | nil => exact ⟨0,by simp [Covers]⟩
  | cons e l ih =>
    obtain ⟨n,hn⟩ := supported.exists (compact_head h)
    obtain ⟨m,hm⟩ := ih (compact_tail h)
    refine ⟨max n m,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl|hp
    · exact supported.mono hn (le_max_left _ _)
    · exact supported.mono (hm _ hp) (le_max_right _ _)

theorem stable (K : Kinematics T) (J : Current T) (h : Covers n l) :
    StableAt J (product T l) (sign (grade l)) (innerIndex n) := by
  induction l with
  | nil => simp [StableAt,product,Physical.grade,sign]
  | cons e l ih =>
    rcases e with ⟨a,f⟩
    rw [product,Physical.grade,sign_xor]
    exact (field_at K J a (h _ (List.mem_cons_self ..))).mul
      (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

def chain : Word → GNS.End
  | [] => 1
  | (a,f)::l => prepend a f * chain l

def localCurrent (z y : ℂ) (o : Bool) (i : Fin 2) :=
  cond o (Ward.left z y i) (Ward.right z y i)

def response (z y : ℂ) (o : Bool) (i : Fin 2) (n : ℕ) (l : Word) : Formal :=
  δ (localCurrent z y o i (innerIndex n)) (chain l) (sign (grade l)) (ket [])

def source (K : Kinematics T) (c : conserved T z y) (o : Bool) (i : Fin 2) :=
  cond o (direct c i) (opposite K c i)

lemma chain_eval (K : Kinematics T) (l : Word) (v : Formal) :
    domainEval K (chain l v) = product T l (domainEval K v) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rcases e with ⟨a,f⟩
    rw [chain,product,Module.End.mul_apply,Module.End.mul_apply,prepend_eval,ih]

lemma current_eval (K : Kinematics T) (c : conserved T z y) (o : Bool) (i : Fin 2)
    (m : ℕ) (v : Formal) :
    domainEval K (localCurrent z y o i m v) = (source K c o i).J standard m (domainEval K v) := by
  cases o
  · exact Ward.adjoint_eval K z y _ _ _ v
  · exact Ward.current_eval K z y _ _ _ v

theorem response_eval (K : Kinematics T) (c : conserved T z y) (o : Bool) (i : Fin 2)
    (n : ℕ) (l : Word) :
    evaluation K (response z y o i n l) =
      (δ ((source K c o i).J standard (innerIndex n)) (product T l)
        (sign (grade l)) (vacuum K):T.H) := by
  rw [← domainEval_val]
  simp only [response,δ,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.mul_apply,
    map_sub,map_smul,current_eval K c,chain_eval,domainEval_ket]
  rfl

end ChargeLimit.Heat.Bridge

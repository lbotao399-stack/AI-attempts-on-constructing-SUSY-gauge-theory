import RetainedPaths.KeyCost

/-! Send to a key in the full physical row. Only the receiving index changes. The original path, order and multiplicity are retained. -/
namespace XuGap.PhysicalKeys
noncomputable section
open scoped BigOperators
open SignedRows RetainedPaths
open GroupedPaths
variable {Ω Y : Type} {N n : ℕ} {α : ℝ}
    (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (key : Fin n ↪ Fin N)

abbrev localLabel (i : Fin n) :=
  label (restrictOpen A key) (restrictPair C key) k i

def liftSend (i : Fin n) : sends (restrictPair C key) k i → sends C k (key i) :=
  fun p => ⟨key p.1,p.2⟩

theorem send_injective (i : Fin n) : Function.Injective (liftSend C k key i) := by
  rintro ⟨j,p⟩ ⟨u,t⟩ h
  have eq : j = u := key.injective (congrArg Sigma.fst h)
  subst u
  have e : p = t := by
    change (Sigma.mk (key j) p : sends C k (key i)) = ⟨key j,t⟩ at h
    exact eq_of_heq (Sigma.mk.inj h).2
  rw [e]

def liftLabel (i : Fin n) : localLabel A C k key i → label A C k (key i) :=
  Sum.map id (Sum.map id (liftSend C k key i))

theorem lift_injective (i : Fin n) : Function.Injective (liftLabel A C k key i) := by
  rintro (r | (p | t)) (s | (q | w)) <;> simp [liftLabel, (send_injective C k key i).eq_iff]
  exact fun h => h

abbrev assignment := ∀ i, label A C k (key i)

def expand (t : ∀ i, localLabel A C k key i) : assignment A C k key :=
  fun i => liftLabel A C k key i (t i)

theorem expand_injective : Function.Injective (expand A C k key) :=
  fun _ _ eq => funext fun i => lift_injective A C k key i (congrFun eq i)

end
end XuGap.PhysicalKeys
#print axioms XuGap.PhysicalKeys.localLabel
#print axioms XuGap.PhysicalKeys.liftSend
#print axioms XuGap.PhysicalKeys.send_injective
#print axioms XuGap.PhysicalKeys.liftLabel
#print axioms XuGap.PhysicalKeys.lift_injective
#print axioms XuGap.PhysicalKeys.assignment
#print axioms XuGap.PhysicalKeys.expand
#print axioms XuGap.PhysicalKeys.expand_injective

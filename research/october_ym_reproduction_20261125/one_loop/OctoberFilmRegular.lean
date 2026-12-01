import YM.Next.STATIONARY.OneLoop.MomentumIntegral

/-! Local holomorphy of October's physical ghost trace at regular routed
endpoints. All maps below use the source's ordered film product. -/
set_option autoImplicit false
noncomputable section
namespace YM.OctoberShell
open Function Lattice RG Wilson Exterior Precision Bloch Laurent Stationary Matrix
variable {ι α : Type} [Fintype α] [DecidableEq α]

private structure Regular (F : Film ι α α) (S : Set Momentum) (x : (Momentum × Momentum)) : Prop where
  tab : ∀ {k : (Momentum × Momentum) → Momentum}, DifferentiableAt ℂ k x → k x ∈ S →
    BillD (fun z => F.tab (k z)) x
  spot : ∀ i {p k : (Momentum × Momentum) → Momentum}, DifferentiableAt ℂ p x → DifferentiableAt ℂ k x →
    k x ∈ S → k x+p x ∈ S → BillD (fun z => F.spot i (p z) (k z)) x
  arch : ∀ i j {p q k : (Momentum × Momentum) → Momentum}, DifferentiableAt ℂ p x → DifferentiableAt ℂ q x →
    DifferentiableAt ℂ k x → k x ∈ S → k x+p x ∈ S → k x+q x ∈ S → k x+(p x+q x) ∈ S →
    BillD (fun z => F.arch i j (p z) (q z) (k z)) x

variable {S : Set Momentum} {z : (Momentum × Momentum)} {F H : Film ι α α}

omit [DecidableEq α] in
private lemma Regular.pay (f : Regular F S z) (g : Regular H S z) : Regular (F.pay H) S z := by
  constructor
  · intro k dk hk; exact (f.tab dk hk).bond (g.tab dk hk)
  · intro i p k dp dk hk hp
    exact ((f.spot i dp dk hk hp).bond (g.tab dk hk)).plus
      ((f.tab (dk.add dp) hp).bond (g.spot i dp dk hk hp))
  · intro i j p q k dp dq dk hk hp hq h
    have h₁ := (f.spot j dq (dk.add dp) hp (by simpa [add_assoc] using h)).bond (g.spot i dp dk hk hp)
    have h₂ := (f.spot i dp (dk.add dq) hq (by simpa [add_assoc,add_comm (q z) (p z)] using h)).bond
      (g.spot j dq dk hk hq)
    have direct := (f.arch i j dp dq dk hk hp hq h).bond (g.tab dk hk)
    exact (((direct.plus h₁).plus h₂).plus ((f.tab (dk.add (dp.add dq)) h).bond (g.arch i j dp dq dk hk hp hq h)))

private lemma Regular.back (f : Regular F S z) (safe : ∀ k ∈ S, IsUnit (F.tab k).det) :
    Regular F.back S z := by
  have inv {k : (Momentum × Momentum) → Momentum} (dk : DifferentiableAt ℂ k z) (hk : k z ∈ S) :
      BillD (fun x => F.coupon (k x)) z := (f.tab dk hk).take (safe _ hk)
  have one i {p k : (Momentum × Momentum) → Momentum} (dp : DifferentiableAt ℂ p z) (dk : DifferentiableAt ℂ k z)
      (hk : k z ∈ S) (hp : k z+p z ∈ S) : BillD (fun x => F.vSpot i (p x) (k x)) z :=
    (((inv (dk.add dp) hp).bond (f.spot i dp dk hk hp)).bond (inv dk hk)).neg
  refine ⟨inv,one,?_⟩
  intro i j p q k dp dq dk hk hp hq h
  have h₁ := (one j dq (dk.add dp) hp (by simpa [add_assoc] using h)).bond (f.spot i dp dk hk hp)
  have h₂ := (one i dp (dk.add dq) hq (by simpa [add_assoc,add_comm (q z) (p z)] using h)).bond
    (f.spot j dq dk hk hq)
  have sum := (h₁.plus h₂).plus ((inv (dk.add (dp.add dq)) h).bond (f.arch i j dp dq dk hk hp hq h))
  exact (sum.bond (inv dk hk)).neg

omit [Fintype α] [DecidableEq α] in
private lemma Regular.weight (f : Regular F S z) (c : ℂ) : Regular (F.weight c) S z :=
  ⟨fun dk hk => (f.tab dk hk).debit c,fun i {_ _} dp dk hk hp => (f.spot i dp dk hk hp).debit c,
   fun i j {_ _ _} dp dq dk hk hp hq h => (f.arch i j dp dq dk hk hp hq h).debit c⟩

omit [Fintype α] [DecidableEq α] in
private lemma Regular.plus (f : Regular F S z) (g : Regular H S z) : Regular (F.plus H) S z :=
  ⟨fun dk hk => (f.tab dk hk).plus (g.tab dk hk),
   fun i {_ _} dp dk hk hp => (f.spot i dp dk hk hp).plus (g.spot i dp dk hk hp),
   fun i j {_ _ _} dp dq dk hk hp hq h => (f.arch i j dp dq dk hk hp hq h).plus (g.arch i j dp dq dk hk hp hq h)⟩

omit [Fintype α] [DecidableEq α] in
private lemma entire_regular (all : ∀ σ, Play F σ) : Regular F S z := by
  have fits (p : Momentum) (w : ℝ) (h : ‖p‖ < w) : p ∈ strip w := fun i =>
    (Complex.abs_im_le_norm _).trans_lt ((norm_le_pi_norm _ i).trans_lt h)
  constructor
  · intro k dk _
    exact (all (‖k z‖+1)).tab.go (fits _ _ (by linarith)) dk
  · intro i p k dp dk _ _
    let w := 1+‖p z‖+‖k z‖
    have room : Avenue w (p z) (k z) := by
      refine ⟨fits _ _ ?_,fits _ _ ?_,fits _ _ ?_⟩ <;> dsimp [w] <;>
        linarith [norm_nonneg (p z),norm_nonneg (k z),norm_add_le (k z) (p z)]
    exact ((all w).spot i).go room dp dk
  · intro i j p q k dp dq dk _ _ _ _
    let w := 1+‖p z‖+‖q z‖+‖k z‖
    have room : Boulevard w (p z) (q z) (k z) := by
      refine ⟨⟨fits _ _ ?_,fits _ _ ?_,fits _ _ ?_⟩,⟨fits _ _ ?_,fits _ _ ?_,fits _ _ ?_⟩,fits _ _ ?_⟩ <;>
        dsimp [w] <;> linarith [norm_nonneg (p z),norm_nonneg (q z),norm_nonneg (k z),
          norm_add_le (k z) (p z),norm_add_le (k z) (q z),norm_add_le (k z) (p z+q z),norm_add_le (p z) (q z)]
    exact ((all w).arch i j).go room dp dq dk

/-- Two outer inverses and three inner scalar denominators suffice for the
holomorphy of the complete, ordered ghost Hessian at complex (p,k). -/
theorem physical_ghost_joint_regular (G : Gauge) (μ : ℝ) (i j : Fslot G) (p k : Momentum)
    (base : soda μ k ≠ 0) (up : soda μ (k+p) ≠ 0) (down : soda μ (k-p) ≠ 0)
    (unit₀ : IsUnit ((coring G μ).tab k).det) (unit₁ : IsUnit ((coring G μ).tab (k+p)).det) :
    DifferentiableAt ℂ (fun z : Momentum × Momentum => (coring G μ).figure i j z.1 z.2) (p,k) := by
  let S : Set Momentum := {v : Momentum | soda μ v ≠ 0}
  have cinder_safe (v : Momentum) (hv : v ∈ S) : IsUnit ((cinder G μ).tab v).det := by
    have ht : (cinder G μ).tab v = soda μ v • (1 : CompM (Foot G) (Foot G)) := by
      simp only [cinder,Film.plus,Pi.add_apply,bareQuarry,Film.cardF,soda,add_smul,Complex.ofReal_pow]
    rw [ht,Matrix.det_smul,Matrix.det_one,mul_one]
    exact (isUnit_iff_ne_zero.mpr hv).pow _
  have inner : Regular (cinder G μ) S (p,k) := entire_regular (fun _ => cinder_fresh)
  have a := (inner.back cinder_safe).weight ((μ^2:ℝ):ℂ)
  have b := (a.pay a).pay a
  have F : Regular (coring G μ) S (p,k) := (entire_regular (fun _ => quarry_p)).plus
    (((b.pay b).pay b).weight ((μ^2:ℝ):ℂ))
  let f : (Momentum × Momentum) → Momentum := Prod.fst
  let m : (Momentum × Momentum) → Momentum := Prod.snd
  have df : DifferentiableAt ℂ f (p,k) := differentiableAt_fst
  have dm : DifferentiableAt ℂ m (p,k) := differentiableAt_snd
  have sub : k+ -p ∈ S := by simpa [S,sub_eq_add_neg] using down
  have ret : (k+p)+ -p ∈ S := by simpa [S] using base
  have both : k+(-p+p) ∈ S := by simpa [S] using base
  have arch := F.arch i j df.neg df dm base sub up both
  have v₀ := (F.tab dm base).take unit₀
  have v₁ := (F.tab (dm.add df) up).take unit₁
  have h₁ := F.spot i df.neg (dm.add df) up ret
  have h₂ := F.spot j df dm base up
  have final := ((v₀.bond arch).less (((v₀.bond h₁).bond v₁).bond h₂)).collects
  simpa only [Film.figure,Film.framePay,neg_add_cancel,add_zero,Film.coupon,Pi.neg_apply,Pi.add_apply,f,m] using! final

#print axioms physical_ghost_joint_regular
end YM.OctoberShell

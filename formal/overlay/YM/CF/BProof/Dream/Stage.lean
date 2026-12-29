--@upstream 1 12
def threes (M:Op Sheet): Stamp:= (1:Op (Fin 1))⊗ₖ M
--@upstream 14 23
lemma threes_inj:Injective threes:=by intro A B h; ext i j; simpa [threes] using Matrix.ext_iff.mpr h ((0:Fin 1),i) ((0:Fin 1),j)
def BB: Stamp:= threes living
def BBz(i:Fin 2):= threes (nodeB i)
lemma BBz_eq(i:Fin 2): BBz i=motion (locus i) BB:= threes_motion ..
@[simp] lemma BBz_zero :BBz 0= BB:=by simp [BBz,BB]
/-- For the adjoint the center does not move the reference pairing. (For SU(5) matter it does,
which is what suppresses the nontrivial center sectors there.) -/
lemma BBz_const (i:Fin 2): BBz i=BB:=by
 rw [BBz,BB]; congr 1; exact colour_center i

def Gig (i:Fin 2)(t:ℝ): Stamp:= threes ((gamma i).seat t)
lemma sealG(i:Fin 2)(t:ℝ): SealH (Gig i t):= threesK ((gamma i).sound t).1 ((gamma i).sound t).2
lemma Gig_s (i:Fin 2): ContDiff ℝ ∞ (Gig i):= threes_s.comp (gamma i).seat_s
@[simp] lemma Gig_0 (i:Fin 2): Gig i 0=BB:=by simp [Gig,BB]
@[simp] lemma Gig_1 (i:Fin 2): Gig i 1=BBz i:=by simp [Gig,BBz,Gamma.seat1]
lemma Gig_z (t:ℝ): Gig 0 t=BB:=by simp [Gig,BB,(gamma 0).stays]
def tightLoop(M:Fin 2→Stamp)(r:ℝ)(i:Fin 2):Prop:=∀ x∈Zone, ‖Gig i x-M i‖≤r
lemma radC : ∃ (M:Fin 2→Stamp)(r:ℝ),0<r ∧ r<1∧∀ i,tightLoop M r i := by -- tune define below
 choose X r h R v using fun i=>(gamma i).rad; obtain ⟨i,hi,V⟩:= Finset.exists_max_image Finset.univ r Finset.univ_nonempty; refine ⟨threes ∘ X,r i,h i,R i,fun i t ht=>?_⟩; show ‖threes _-threes _‖≤_; rw [threes_sub]; exact (replicas_bound _).trans ((v i t ht).trans (V i (Finset.mem_univ _)))
-- dictionary orientation g (from e0)

def wing (i:Fin 2):= (scene i).wind
def XG(i:Fin 2)(s:ℝ): Ballot:= scaledV (wing i s) apex
def TG(i:Fin 2)(s t:ℝ): Stamp:= threes ((scene i).brace s t)
lemma TG_s (i:Fin 2): ContDiff ℝ ∞ (Function.uncurry (TG i)):=threes_s.comp (scene i).brace_s
lemma TG_seal(i:Fin 2)(s t:ℝ):SealH (TG i s t):= threesK ((scene i).checkpointU ..).1 ((scene i).checkpointU ..).2
lemma XG_s(i:Fin 2): ContDiff ℝ ∞ (fun s=> (XG i s).val):= contDiff_const
lemma XG0(i:Fin 2): XG i 0=apex:=by apply Subtype.ext; rw [XG,wing,(scene i).wind0]; exact act_one ..
lemma XG1(i:Fin 2): XG i 1= scaledV (locus i) apex:=by rw [XG,wing,(scene i).wind1]
lemma Xgz(s:ℝ): XG 0 s=apex:=by apply Subtype.ext; rw [XG,wing,(scene 0).windZ]; exact act_one ..
lemma compass(g:E)(B:Vect): motion g (Pair.fullM B)= Pair.fullM (turn g B):= (Pair.full_cong g B).symm
lemma TG_first (i:Fin 2)(s:ℝ): TG i s 0= Pair.fullM (XG i s).val:=by
 rw [TG,(scene i).beginT (by norm_num), threes_motion]; exact compass (wing i s) apex.val
lemma TG_flat (i:Fin 2)(s:ℝ): TG i s 1= BB:=by rw [TG,(scene i).bT _ _ (by norm_num) (by norm_num)]; rfl
lemma TG_Gig (i:Fin 2)(s:ℝ){t:ℝ}(h:1≤t): TG i s t=Gig i (ease s* tertiary t):=by unfold TG Gig; rw [(scene i).later _ _ h]
lemma TG_gig (i:Fin 2)(s:ℝ){t:ℝ}(h:1≤t): ∃ u∈ Zone, TG i s t= Gig i u:=by obtain ⟨ha,hb⟩:= easeZ s; have hi:tertiary t∈Zone:= easeZ _; exact ⟨_,⟨mul_nonneg ha hi.1,mul_le_one₀ hb hi.1 hi.2⟩, TG_Gig i _ h⟩ -- tune
--@upstream 59 66
lemma TG_d(i:Fin 2)(v:ℝ): TG i 0 v=BM 1 v:=by rw [TG,(scene i).brace_d, BM,one_mul]
lemma TG_z(s v:ℝ): TG 0 s v= BM 1 v:=by rw [TG,(scene 0).braceZ, BM,one_mul] -- not stationarity assertions for numeric refs?
lemma TG_tall (i:Fin 2){t:ℝ}(h:7/4≤t): TG i 1 t=BBz i:=by rw [TG_Gig _ _ (by linarith),ease_one,ter_up h,one_mul,Gig_1]
end YM.CF.BProof.Dream

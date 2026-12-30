--@upstream 1 11
lemma authorize (a c l:ℝ){b:ℝ}(hb:0<b)(hc:0≤c): ∀ᶠ w:Side in atTop, (3/2:ℝ)^4*(priceθ B q*((Vale.cell q B B 0).val:ℝ)^4*w.val^4+(a-Real.log (Nova.goodShare b l (Vale.cell q B B 0*w*3)/4/2)/81)) ≤ Real.log 2*w.val^4 ∧ c/(Nova.goodShare b l (Vale.cell q B B 0*w)/4)+1 ≤ (2:ℝ)^(w.val^4) := by
 obtain ⟨C,hC,M,H⟩ := YM.CF.Mint.share_inv l hb
 set z := Vale.cell q B B 0
 have hR : 0 < Real.log 2 := Real.log_pos (by norm_num)
 have hw : Tendsto (fun w:Side => w.val) atTop atTop := tendsto_atTop_mono (fun _ => le_rfl) (tendsto_atTop_atTop.mpr fun n => ⟨⟨n+1,Nat.succ_pos n⟩,fun a h => (Nat.le_succ n).trans h⟩)
 have z0 : (0:ℝ) < z.val := by exact_mod_cast z.property
 -- the logarithm of the share is at most linear in the side
 have h1 : Tendsto (fun w:Side => (|a|+Real.log (8*C*(3*z.val:ℝ)^M)+M*(w.val:ℝ))/(w.val:ℝ)^4) atTop (𝓝 0) := by
  have t1 : Tendsto (fun n:ℕ => ((n:ℝ)^3)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have t2 : Tendsto (fun n:ℕ => ((n:ℝ)^4)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop)
  have t3 := ((t2.const_mul (|a|+Real.log (8*C*(3*z.val:ℝ)^M))).add (t1.const_mul (M:ℝ))).comp hw
  simp only [mul_zero,add_zero] at t3
  refine t3.congr fun w => ?_
  have w0 : (0:ℝ) < w.val := by exact_mod_cast w.property
  simp only [Function.comp]; field_simp
 have h2 : Tendsto (fun w:Side => (4*c*C*(z.val:ℝ)^M)*((w.val:ℝ)^M/(2:ℝ)^w.val)+(1/2:ℝ)^w.val) atTop (𝓝 0) := by
  have t1 := (tendsto_pow_const_div_const_pow_of_one_lt M (r:=(2:ℝ)) (by norm_num)).comp hw
  have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).comp hw
  simpa using (t1.const_mul (4*c*C*(z.val:ℝ)^M)).add t2
 filter_upwards [h1.eventually (ge_mem_nhds (show 0 < Real.log 2/(2*(3/2)^4) by positivity)),h2.eventually (ge_mem_nhds one_pos)] with w g1 g2
 have w1 : (1:ℝ) ≤ w.val := by exact_mod_cast w.property
 have w0 : (0:ℝ) < w.val := by linarith
 constructor
 · have s0 := Nova.goodShare_pos (l:=l) hb (z*w*3)
   have e : ((z*w*3:Side).val:ℝ)=3*z.val*w.val := by push_cast [PNat.mul_coe]; norm_num; ring
   have k1 : -Real.log (Nova.goodShare b l (z*w*3)/4/2) ≤ Real.log (8*C*(3*z.val:ℝ)^M)+M*w.val := by
    rw [← Real.log_inv]
    have k2 : (Nova.goodShare b l (z*w*3)/4/2)⁻¹ ≤ (8*C*(3*z.val:ℝ)^M)*(w.val:ℝ)^M := by
     have := H (z*w*3); rw [e,mul_pow] at this
     calc _ = 8*(Nova.goodShare b l (z*w*3))⁻¹ := by field_simp; norm_num
      _ ≤ _ := by linarith
    refine (Real.log_le_log (by positivity) k2).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have := Real.log_le_self w0.le
    gcongr
   have z1 : (1:ℝ) ≤ z.val := by exact_mod_cast z.property
   have k0 : 0 ≤ Real.log (8*C*(3*z.val:ℝ)^M)+M*w.val := by
    have p1 : (1:ℝ) ≤ (3*z.val:ℝ)^M := one_le_pow₀ (by linarith)
    have p2 : (1:ℝ) ≤ 8*C*(3*z.val:ℝ)^M := by nlinarith
    have := Real.log_nonneg p2; positivity
   rw [div_le_iff₀ (by positivity)] at g1
   have k3 : priceθ B q*((z.val:ℝ))^4*w.val^4=Real.log 2/(2*(3/2)^4)*w.val^4 := by unfold priceθ; change Real.log 2/(2*((3/2:ℝ)^4)*(z.val:ℝ)^4)*_*_=_; field_simp
   rw [k3]
   have := le_abs_self a
   have k4 : a-Real.log (Nova.goodShare b l (z*w*3)/4/2)/81 ≤ Real.log 2/(2*(3/2)^4)*w.val^4 := by linarith
   calc _ ≤ (3/2:ℝ)^4*(Real.log 2/(2*(3/2)^4)*w.val^4+Real.log 2/(2*(3/2)^4)*w.val^4) := by gcongr
    _ = _ := by field_simp; ring
 · have s0 := Nova.goodShare_pos (l:=l) hb (z*w)
   have e : ((z*w:Side).val:ℝ)=z.val*w.val := by push_cast [PNat.mul_coe]; rfl
   have k1 := H (z*w); rw [e,mul_pow] at k1
   have p0 : (0:ℝ) < 2^w.val := by positivity
   have k2 : c/(Nova.goodShare b l (z*w)/4)+1 ≤ (2:ℝ)^w.val := by
    have : c/(Nova.goodShare b l (z*w)/4)=4*c*(Nova.goodShare b l (z*w))⁻¹ := by field_simp
    rw [this]
    have g3 := mul_le_mul_of_nonneg_right g2 p0.le
    have e2 : ((4*c*C*(z.val:ℝ)^M)*((w.val:ℝ)^M/(2:ℝ)^w.val)+(1/2:ℝ)^w.val)*2^w.val=4*c*(C*((z.val:ℝ)^M*(w.val:ℝ)^M))+1 := by
     rw [add_mul,← mul_pow]; norm_num; field_simp
    rw [e2,one_mul] at g3
    have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 4*c by positivity)
    linarith
   exact k2.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (by norm_num) _))
variable {K:Calibration}{P:SpanCal K}{e:ℝ}
lemma marks (J:Tiling K): K.c K.q=Vale.cell J.d' K.B K.B 0*J.qcount K.q ∧ K.c (K.q*(3:Side))=Vale.cell J.d' K.B K.B 0*J.qcount K.q*3:=by
 have hp:(K.c K.q).val=(Vale.cell J.d' K.B K.B 0).val*(J.qcount K.q).val:=by
  unfold Calibration.c Vale.cell Cube.CSide Vale.mesh; simp [Cube.More]; nth_rw 1 [J.ruler K.q (big_one K)]; simp; ring
 have h:(K.c K.q)=(Vale.cell J.d' K.B K.B 0)*(J.qcount K.q):=PNat.eq (hp.trans (PNat.mul_coe _ _).symm)
 refine ⟨h,?_⟩; rw [← h]
 have h3:(K.c (K.q*(3:Side))).val=(K.c K.q).val*3:=by unfold Calibration.c Vale.cell Cube.CSide Vale.mesh; simp [Cube.More]; ring
 exact PNat.eq h3
lemma authorization (p: Venue P e)(J:Tiling K)(t:p.θ=priceθ K.B J.d')(x: ((Filter.eventually_atTop.mp (authorize K.B J.d' (Real.log (2*hiDr P)+2) (hmark p) P.l' P.spanX.pos (hmark_p p))).choose≤ J.qcount K.q)) : (3/2:ℝ)^4 * season p J ≤ Real.log 2*(clicks J K.q) ∧ creditA p K.q+1 ≤ (2:ℝ)^(clicks J K.q) := by
 obtain ⟨s,v⟩:= (Filter.eventually_atTop.mp (authorize K.B J.d' (Real.log (2*hiDr P)+2) (hmark p) P.l' P.spanX.pos (hmark_p p))).choose_spec (J.qcount K.q) x
 obtain ⟨e1,e2⟩:=marks (K:=K) J
 have hp:((K.c K.q).val:ℝ)=(Vale.cell J.d' K.B K.B 0).val*(J.qcount K.q).val:=by rw [e1]; push_cast [PNat.mul_coe]; rfl
 constructor
 · unfold season plusV minDr; rw [t,hp,e2,mul_pow]; simp only [clicks,Nat.cast_pow]; convert s using 1; ring
 · unfold creditA minDr; rw [e1]; exact v
end YM.CF.Buffered.Concert
#print axioms YM.CF.Buffered.Concert.authorization

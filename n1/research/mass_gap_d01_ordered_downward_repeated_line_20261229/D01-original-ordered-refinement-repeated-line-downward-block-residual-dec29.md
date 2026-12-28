# Ordered refinement of the downward and single-quaternion residual decompositions

Research only. Combine exact paid estimates of **3717e592…** (A singular blocks) and **72b8b946…** (defect quaternion excitation line) WITHOUT assuming their adaptive projectors commute. Same original full retained ket, same actual Probe and q units. This is an exact residual reduction, not a global bound or physical U09 closure.

Use notation of those two notes. On full BΠ after exact paid gR and τH pieces, remaining positive singleton component is b_c=v A†D_+ A_c D_-, normalized by common Λ. Other same-chirality projected row w has singleton normalized vector u'_d=w E_d U, U=Xh_-^T D_-; actual two same-sign projected coefficient is normalized wedge times Λ. Set Q=Q_v quaternion rank-one projector onto span(v,Jv) (complex dimension2) when v≠0, else middle term zero. Let Q_I be full uncut A†A singular projections and λ_I, actual ties grouped; b_{c,IJ}=v Q_I A† D_+ A_c D_- Q_J. For any fixed L>0 let paid A terms be those with λ_I≤x^L sqrt(1+λ_J²), and down the complementary terms. Previous 3717… gives actual squared-singleton bound

     [Λ (Σ_c ||b_c^paid||)^2] ≤ ε_N.                            (1)

This is stronger than just wedge variation. 72b8… independently gives

 [Λ (Σ_c||b_c(1−Q)||)(Σ_d||u'_d||)] ≤ ε_N,
 [Λ (Σ_c||b_c Q||)(Σ_d||u'_d(1−Q)||)] ≤ ε_N.                    (2)

Therefore the *same actual double-row wedge error* differs from the following residual only by rapid absolute sum:

                    Λ (b_c^down Q) ∧ (u'_d Q).                  (3)

Indeed first split the wedge by Q and (1−Q) using (2), then split b_c=b_c^paid+b_c^down **before right multiplication by Q**. The wedge of b_c^paid Q is rapidly summable by (1), contraction norm≤1 and Cauchy with [Λ(Σ||u'_d||)²]≤P_N from true one-micro Probe. No commutation of Q with any Q_I/Q_J used. This ordered residual refinement is valid even when Q is nontrivial superposition across all A singular bands. Deficient BΠ positive rows still zero. Actual kernel positive marks/physical contacts retain their previous separate treatment.

One may further replace the U in the downward terms by its Q-parallel part, again with order fixed, but care: b_down includes SELECTED ordered (I,J); U_perp Q_J components multiply A singular projections and β_I before Q. For each block, define β_I=v Q_I A†D_+ h_+; numerical ||β_I||≤√q P_N||vQ_I||≤√qP_N||v||. Then

 b_{c,IJ}=β_I E_c U Q_J.

Split U=U Q + U(1−Q) before Q_J, then final right Q. The perp part bound Σ_c||β_I E_c U(1−Q) Q_J Q||≤√qP_N||v||||U_perp||. By 72b8… (4) its squared Λ norm rapid independent of ratio λ_I/λ_J. Sum fixed output-dimensional number of down blocks; wedge with u'_d Q costs polynomial. Thus remaining residual may be written solely as

            Λ Σ_(I,J down) (β_I E_c U Q Q_J Q) ∧ (w E_d U Q).   (4)

This is an ordered product of projectors; Q Q_J Q on a COMPLETE quaternion line is a scalar t_J² Q, where t_J=||v Q_J||/||v||. Indeed Q_J quaternion-real Hermitian projector, compression to the invariant quaternion line Q is Hermitian quaternion-linear 1×1, hence real scalar; or using normalized v,Jv, diagonal entries equal, and off-diagonal vanish by skew symplectic orthogonality of Q_J v with Jv. In particular 0≤t_J≤1 and Σ_J t_J²=1, with J distinct actual A singular subspaces. Hence (4) becomes exactly

         Λ Σ_(I,J down) t_J² (β_I E_c U Q) ∧ (w E_d U Q).        (5)

Its isolated block absolute sum bounded by C qP_N [Λ ||vQ_I|| t_J² ||U Q||HS²], since ||β_I||≤√qP_N||vQ_I|| and second actual row cap √qP_N. In particular if either t_I or t_J is pointwise small on a given event then this bound has that factor, although no assertion it pays an arbitrarily large remaining moment without actual source control. Signed sum over all native c of the original b_down block is zero when I≠J, but after replacing U by UQ (subtracting paid perp piece) its signed sum need only be small in the same integrated wedge norm, not identically zero; preserve that distinction.

This exactly identifies a repeated-complete-quaternion-line downward cross obstruction with simultaneous support of the defect excitation in the higher input A singular band I and lower output band J. It makes no independence claim between A and Q, and no numerical bound for the remaining weighted product. The existing opposite/same-line distinct positive moments do not prove it: P_s(f,e) annihilates exactly parallel same-sign quaternion excitations, whereas two individually projected complex rows within Q can wedge nonzero. Any physical control must use actual native spectral partition cancellation, a joint source-weighted repeated-line bound, or stronger observer property; simple arbitrary A-tail Markov is not legitimate under full Λ. This is a residual algebra refinement, no criterion change or score.

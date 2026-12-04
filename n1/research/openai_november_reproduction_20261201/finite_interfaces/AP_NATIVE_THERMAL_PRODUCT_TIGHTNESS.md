# X4: individual thermal gap tightness controls completed products at fixed AP circumference

Keep the original positive physical transfer, its signed AP denominator \(Z_N\), gauge projection, and actual coherent contact-completed word product. Write \(S=T/\|T\|\), \(H=-a^{-1}\log S\), \(\mathcal T=Na\), and \(\rho=S^N/\operatorname{Tr}S^N\). Assume \(0<\mathcal T_-\le\mathcal T\le\mathcal T_+<\infty\) on the fixed-volume sequence. Initially take the physical transfer injective; a zero eigenspace is handled below. There is no replacement vacuum. For an actual bounded physical mark \(A\), let
\[
\|A\|_\rho=\|A\rho^{1/2}\|_2,\qquad
d\mu_A(\lambda)=\sum_{i,j}\rho_j\,|A_{ij}|^2\,\delta_{E_i-E_j}(d\lambda).
\]
These are native AP gap weights. The same formulation via the difference generator on Hilbert–Schmidt space applies with a trace-class thermal density without specifying an eigenbasis. The real-time evolution \(\alpha_t(A)=e^{itH} A e^{-itH}\) preserves gauge and grading, and is an isometry in \(\|\cdot\|_\rho\). It is only used to prove the criterion, not to alter the measured word.

**Claim.** Uniformly operator-bounded families \(A_N,B_N\) whose individual \(\mu_{A_N},\mu_{B_N}\) are uniformly tight on the physical gap axis have uniformly tight \(\mu_{A_NB_N}\). With adjoints subject to the same hypotheses, these completed words form a graded \(*\)-algebra of thermally tight families. This does not require any uniform operator-norm energy commutator. In particular the short-clock contact continuity test reduces to the generating marks for this class, rather than a separate hypothesis on every product.

Let \(d_A(t)=\|\alpha_t(A)-A\|_\rho\), so \(d_A(t)^2=\int |e^{it\lambda}-1|^2d\mu_A\). Tightness implies uniform small-time continuity (split at \(|\lambda|=L\), using \(t^2L^2\) inside and 4 outside). Conversely,
\[
 \mu_A(|\lambda|\ge2/\tau)\le \frac1{\tau}\int_0^\tau d_A(t)^2\,dt
\]
by averaging \(2(1-\cos(t\lambda))\) and using \(|\sin(\tau\lambda)/(\tau\lambda)|\le 1/2\). In either direction limsup along a cutoff sequence suffices.

For \(R>0\), define the Gaussian analytic test \(B_R=\int g_R(t)\alpha_t(B)dt\), \(g_R(t)=R(2\pi)^{-1/2}e^{-R^2t^2/2}\). Its cutoff thermal distance is exactly
\[
 \epsilon_B(R)^2=\|(B-B_R)\rho^{1/2}\|_2^2
  =\int (1-e^{-\lambda^2/(2R^2)})^2\,d\mu_B
  \le \|B\|^2(L^2/2R^2)^2+\mu_B(|\lambda|>L).
\]
It is uniformly small by first taking \(L\) large and then \(R\) much larger. The analytic transfer shift gives
\[
 \|\rho^{-1/2}B_R\rho^{1/2}\|
 \le M_B e^{\mathcal T_+^2R^2/8}\quad(\|B\|\le M_B).
\]
Explicitly the bounded extension is \(\int g_R(t+i\mathcal T/2)\alpha_t(B)\,dt\): the \(ij\) entries multiply by \(e^{\mathcal T(E_i-E_j)/2}e^{-(E_i-E_j)^2/(2R^2)}\), and the shifted Gaussian has \(L^1\) norm \(e^{\mathcal T^2 R^2/8}\). Thus no unbounded modular inverse is applied to a measured amplitude. All integrals can be taken weakly in operator space and verified on finite spectral cuts.

Expand \(\alpha_t(AB)-AB=\alpha_t(A)(\alpha_t(B)-B)+(\alpha_t(A)-A)B\), then split the second right multiplier into \(B_R+(B-B_R)\). Left multiplication is operator-bounded on the actual thermal Hilbert–Schmidt vectors. Moving only \(B_R\) through \(\rho^{1/2}\) establishes the explicit contact modulus
\[
 d_{AB}(t)\le M_A d_B(t)+M_B e^{\mathcal T_+^2R^2/8}d_A(t)+2M_A\epsilon_B(R).
\]
First take \(R\) fixed to control the last term, then send \(t\to0\); reversing these limits would not work. The same estimate controls the right multiplication norm of a thermally vanishing bounded sequence \(X_N\): \(\|X_NB_N\|_\rho\le M_Be^{\mathcal T_+^2R^2/8}\|X_N\|_\rho+(\sup\|X_N\|)\epsilon_B(R)\). Thus a bounded null sequence is a two-sided null ideal inside the thermally tight class, with left multiplication immediate. Include tightness for adjoints when claiming the \(*\) statement.

For fixed AP circumference the original Euclidean reflected self-read is \(K_A(s)=\int e^{-s\lambda}d\mu_A\). The negative gap detailed-balance relation is \(d\mu_A(-v)=e^{-\mathcal Tv}d\mu_{A^\dagger}(v)\) on \(v>0\). For \(0\le s\le\mathcal T_-/2\), split at \(|\lambda|=L\), and bound:
\[
 |K_A(s)-K_A(0)|\le M_A^2(e^{sL}-1)+\mu_A(\lambda>L)+M_A^2 e^{-\mathcal T_-L/2}.
\]
This applies on actual integer clocks \(s=ka\). By polarization it also controls mixed Euclidean short-clock Grams for finitely many bounded words, because tightness of gap measures persists under linear combinations by Hilbert–Schmidt triangle inequality on spectral projections. Any previously established interior common-limit Gram then extends continuously to the completed cut for this class with no surviving hidden product escape. This does not establish those common interior limits.

If \(T\) has a zero eigenspace and \(P=1_{(0,\infty)}(T)\), also require the native cut mass \(q_A=\|P^\perp A\rho^{1/2}\|_2\) and \(q_B\) tend to zero (corresponding adjoint tests when needed). Apply the above estimate on \(P\mathcal H\) with \(A^P=PAP\), \(B^P=PBP\). The difference \(PABP-A^PB^P=PA P^\perp BP\) has thermal norm at most \(M_Aq_B\) and cannot spoil limsup tightness by spectral projection contraction. The outgoing kernel term is bounded by \(M_Aq_B+M_Be^{\mathcal T_+^2R^2/8}q_A+M_A\epsilon_{B^P}(R)\): split \(B^P\) through its same analytic test to move its finite approximation across \(\rho^{1/2}\). This preserves the genuine zero-power cut; kernel terms do not contribute on separated Euclidean clocks.

**Why fixed circumference enters.** On a three-level Hilbert space take \(H_n=\operatorname{diag}(0,1,n)\), \(\mathcal T_n=n\), \(B\) the unit off-diagonal swap of levels 0 and 1, and \(A\) the swap of 1 and \(n\). One can grade levels by \(+,-,+\), making both marks odd. \(\mu_B\) is supported on \(\pm1\); \(\mu_A\)'s total mass tends to zero. But \(AB=|n\rangle\langle0|\), and its atom at \(n\) has weight \(\rho_0\to1\). Uniform boundedness and individual thermal tightness do not suffice in the subsequent infinite-time limit. This explains the necessity of retaining a second uniform energy/locality input for that step, e.g. the separated-block multiplier criterion.

For the actual bounded coherent magnetogluino the theorem gives a generator-level **conditional** product test: bound its native AP physical gap tails on an actual trajectory, and at fixed circumference the completed polynomial family inherits boundary continuity. Strict-subpole separated vanishing excludes tightness for generators normalized to a nonvanishing contact norm: on any fixed physical gap window their relative mass tends to zero. For unrescaled marks with vanishing contact norm, absolute tightness could instead be vacuous. No bound at the prospective tuned mass is claimed. In particular neither X3 nonzero odd norm nor the full X4 requirement is scored here.

[Exact finite-matrix replay](check_ap_thermal_product_tightness.mjs).

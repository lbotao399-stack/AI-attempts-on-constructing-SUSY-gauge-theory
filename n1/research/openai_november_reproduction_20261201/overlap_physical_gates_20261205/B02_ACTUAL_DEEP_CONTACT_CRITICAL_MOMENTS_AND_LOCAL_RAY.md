# Fixed-cutoff moment obstruction for the true deep local contact, and a conditional subcritical ray bound

Use the original massless AP vacuum \(\nu_0=p_0\,d\mu_g/Z_0\) on the true admitted adjoint overlap, \(\beta=4\log N\), and the actual exponential local estimating contact \(J^2\) of the winding-source comparison. Set \(A_J=D+J^2\), \(p_J=\operatorname{Pf}(CA_J)\), and for an actual one-chirality gauge-covariant projection \(P\) of complex rank at least four put \(T=P A_J^{-1} P\) on its range. The positive original quartic estimating numerator is \(G_J=p_J e_2(\{\mu_i(T)\})\), with eigenvalues counted per quaternionic line. The physical \(O(N^{-2})\) row factor can be included throughout; it is a strictly positive number at any fixed cutoff and cannot remove a divergent moment.

## 1. Real rough AP one-quartet shells forbid third or higher rooted moments

The actual full-Haar resonance results in main **thermal_resonance_source_moments.md** and **thermal_resonance_rough_energy.md** supply, at each sufficiently fine fixed cutoff and all sufficiently small \(u>0\), a collar shell of original-vacuum probability \(\ge c_{N,\beta}u^6\) with \(u/4<\sigma_{\min}(D)<u\), one unique nonexceptional soft quartet and next singular value \(\ge c/N\). These are true neutral index-zero fields, not added species; they can simultaneously have all plaquette chords comparable to \(\beta^{-1/2}\) and correct running mean Wilson energy. The constant in the shell lower need not stay positive uniformly in the cutoff.

On these invertible shells \(p_0\le\sigma_{\min}^2\le u^2\) by literal quartet multiplicity and all remaining overlap singular values at most one. At fixed finite lattice \(J^2\) is strictly positive, with \(j_N=\min_x J(x)^2>0\). Thus \(\Re A_J\ge j_N I\), its minimum singular value is at least \(j_N\), and \(p_J\) has a uniform, possibly very small, strictly positive lower bound at that fixed cutoff, including on the exact zero limits. Likewise
\[
 T\ge \frac{j_N}{(1+\|J^2\|)^2}\,1_{\operatorname{ran}P}
\]
since \(P A_J^{-1}P\) is Hermitian on its fixed chirality, and \(\Re A_J^{-1}=A_J^{-*}(\Re A_J)A_J^{-1}\). It follows that \(e_2(\{\mu_i(T)\})\) has a strictly positive fixed-cutoff lower bound even for the original gauge-dependent chiral source projection; rank at least four is needed. Neither argument requires the actual small quartet to have a cutoff-uniform detected amplitude.

Consequently, on disjoint shells \(u=4^{-k}\), both \(p_J/p_0\) and \(G_J/p_0\) are bounded below by \(c_N u^{-2}\). For every real \(q\ge3\) the sums of their \(q\)-th moments dominate \(c_{N,\beta,q}\sum_k 4^{k(2q-6)}\). In particular
\[
 \mathbb E_{\nu_0}(p_J/p_0)^q
 =\mathbb E_{\nu_0}(G_J/p_0)^q=+\infty,\quad q\ge3,
\]
already on those actual rough thermal one-quartet shells. The same holds for the exponential moments \(\mathbb E_{\nu_0}e^{q\ell_{\rm deep}}\) of the true rooted deep contact logarithm with any fixed positive spectral cutoff \(\eta\), where \(H=J^2(1+J^2)^{-1}\) and
\[
 \ell_{\rm deep}=\tfrac12\log|\det(1+H^{1/2}K_{\rm deep}H^{1/2})|,
 \qquad K_{\rm deep}=\mathbf 1_{0<|D|<\eta}(D^{-1}-1).
\]
Indeed the exact full log differs from this deep log by the known constant scalar \(\frac12\log\det(1+J^2)\) and a bounded quantity \(\frac12\|H^{1/2}K_{\rm hard}H^{1/2}\|_1\le C_R/\eta\), pointwise at fixed \(\eta,N\). This obstruction is compatible with the actual finite \(L^p\) hard-log estimate and does not assert divergence of the **first** rooted/raw moment (which is finite at each finite lattice, without a uniform ratio bound). It rules out an \(L^3(\nu_0)\)-based Holder strategy or stronger moment assumption for the stated bare-normalized root observable. Moderate Weyl counts and true thermal roughness do not eliminate it.

## 2. An actual subcritical analytic comparison conditional on a genuine neutral anchor

On the same fixed-exterior local chart as **B02_CUT_CONDITIONAL_ANALYTIC_ANCHOR_FOUR_ROW.md**, center at an actual neutral anchor \(U_*\) with \(a=p_0(U_*)/M>0\), \(M=p_J(U_*)\), and let \(B=G_{2J}(U_*)\). The controlled complex local chart gives \(|p(z)|\le C_R M\), \(|G_J(z)|\le C_R B\) on a fixed polydisk; this was true cutoff-independent local Gram, not a full-volume analytic estimate. On sufficiently short real radial lines through the center (in actual product Haar coordinates), put \(f(z)=p(zv)/M\), with unit component-compatible real direction \(v\). Uniform constants may depend on the finite number of changed links and real radius, never cutoff. \(|f|\le C_R\) on the scaled complex disk of radius four and \(f(0)=a\). By Jensen the number \(m\) of zeros in a radius-\(3\) disk is at most \(C_R(1+\log(1/a))\). Remove all zeros within a zero-free radius between two and three by the disk Blaschke product; the quotient is zero-free there, bounded by \(C_R\), and has modulus at least \(a\) at zero. Harnack applied to its log deficit gives on the real unit radial interval a lower modulus bound \(c_R a^{C_R}\). Each removed factor has magnitude at least \(|t-\Re z_i|/C_R\) there. Thus for \(0<q-1=\delta\le c_R/(1+\log(1/a))\), the inverse integral \(\int_0^1 |f(t)|^{-\delta}dt\) is bounded by a cutoff-independent constant. Explicitly choose \(c_R\) so \(m\delta\le1/2\); generalized Holder reduces the product of singular factors to the uniform integrals \(\int_0^1 |t-x|^{-m\delta}dt\le C\), with the zero-free factor loss \(a^{-C_R\delta}\le C_R\). If \(m=0\) no product is needed, and real zeros themselves are measure zero. Integration in the finitely many angular directions and the radial Haar Jacobian preserves this upper bound; polar radial powers are bounded on the chosen fixed smaller chart.

On that real chart the original touched Wilson factors oscillate in log by at most a prescribed small constant \(\delta_R\beta\) from the center, and the collar and Haar Jacobians have fixed positive comparison. Its true bare denominator is bounded below by \(c_R M a^{d+1}e^{-\delta_R\beta}\) times the common central gauge factor and chart volume, by the actual Cauchy-neighborhood argument of the prior packet (\(d=3|S_R|\)). We therefore obtain the **actual local conditional** estimate
\[
 \mathbb E_{\nu_0(\,\cdot\,\mid\mathrm{exterior,chart})}
       \big[(G_J/p_0)^{1+\delta}\big]
 \le C_R e^{2\delta_R\beta}\,
        a^{-(d+1)} (B/M)^{1+\delta}.
\]
The same argument treats \(p_J/p_0\) by using its real local supremum bounded from the corresponding \(2J\) comparison. This is only a conditional subcritical supplier. With anchor \(a\ge c>0\), a fixed exponent \(1+\delta>1\) is legitimate on these exteriors; with \(a\) polynomially small, the proof grants only \(\delta=O(1/\log N)\). On all-bare-zero charts it grants nothing and cannot divide raw exceptional source by a zero gauge normalizer. The original rough/full conditional prevalence and global first-moment bound are not assumed or proved. The divergence at \(q\ge3\) in §1 remains an absolute constraint on strengthening this approach. No B02 closure or score change.

## 3. An unconditional subextensive bound on the true raw rooted pressure, including zero fibers

The local exponential contact does not add an extensive penalty to the existing global capped-pressure upper bound. For any \(\eta_c\in(0,1)\), define the positive spectral cap \(\widehat p_{\eta_c}=\det(|D|\vee\eta_c)^{1/2}\). This is a supplier for an inequality, not a new gauge probability or mass. Write \(D=U|D|\) with the polar unitary extended arbitrarily on the kernel; set \(D_c=U(|D|\vee\eta_c)\), \(R_0=D_c^{-1}D\), a contraction. On every original gauge field, including zeros,
\[
 D+J^2+tP=D_c(R_0+D_c^{-1}J^2+tD_c^{-1}P).
\]
For fixed \(0\le t\le1\), the rank-\(r\) last summand changes the product of singular values by bounding its first \(r\) largest factors by \(1+C/\eta_c\) and applying the rank interlacing bound to all remaining factors. For the middle term the singular values satisfy \(s_j(D_c^{-1}J^2)\le C_R\eta_c^{-1}\exp(-c_Rj^{1/4})\), because the number of mask sites up to distance \(L\) is \(O_R((1+L)^4)\), with fixed internal multiplicity. Adding this term to the contraction \(R_0\) costs at most \(\prod_j(1+s_j(D_c^{-1}J^2))\) in determinant. Summing its logarithm at \(j\asymp(1+|\log\eta_c|)^4\) and using original positive Pfaffian orientation yields
\[
 \operatorname{Pf}(C[D+J^2+tP])
 \le \widehat p_{\eta_c}\,
       \exp\big[C_R(1+|\log\eta_c|)^5+C_r(1+|\log\eta_c|)\big].
\]
This costs neither division by \(p_0\) nor any localized inverse hypothesis, and every original raw zero stratum is included. The actual \(G_J\) is bounded by its full \(t=1\) Pfaffian since all selected chiral source coefficients are nonnegative at \(D+J^2\); likewise \(p_J\) is the \(t=0\) case.

Use the true full-space capped partition estimate accompanying main **massless_relative_pressure.md**, at \(\eta_c=\beta^{-1/30}\): \(Z_0^{-1}\int\widehat p_{\eta_c}\,d\mu_g\le \exp(CV\beta^{-1/40})\). Its proof separates the high energy complement with the true gauge pressure, and therefore includes singular fibers rather than integrating a formal \(1/p_0\) ratio on them. It follows that the true normalized raw rooted \(p_J\) and \(G_J\) integrals are at most
\[
 \exp\big[CV\beta^{-1/40}+O_R((1+\log\beta)^5)\big].
\]
For example, on original positive vacuum support this also yields the genuine deep-log upper tail
\[
 \Pr_{\nu_0}(\ell_{\rm deep}>L)
 \le \exp[CV\beta^{-1/40}+O_R((1+\log\beta)^5)+C_R/\eta-L]
\]
using the fixed-spectrum hard/deep determinant comparison, with \(\eta=\beta^{-1/24}\) or another actual hard estimator threshold. This is a one-sided subextensive bound. It is much larger than the \(O(\log N)\) budget needed to pay a fixed microscopic winding cost, and does not contradict the fixed-cutoff \(q\ge3\) divergence. It does improve the unconditional raw bound's scope without replacing the needed first-moment estimate by a higher moment.


## 4. Exact nonnegative decomposition of the auxiliary quartic: its vacuum-contact pressure really matters

An exact GW dilation identity improves the size of the chiral compression and separates what must be controlled. On any actual field let \(W=J^2>0,\ A_J=D+W,\ R_W=(1+W)^{-1}\). The relation \(D^\dagger D=\operatorname{Re}D\) and \(WR_W=1-R_W\) give the **noncommuting** identity
\[
 \operatorname{Re} A_J-A_J^\dagger R_W A_J
   =(1-D)^\dagger WR_W(1-D).
\]
Indeed expand \(A_J^\dagger R_W A_J\), use \(W-WR_WW=WR_W\), and group its two mixed terms. Thus
\[
 \operatorname{Re} A_J^{-1}
  =R_W+A_J^{-*}(1-D)^\dagger WR_W(1-D)A_J^{-1}.
\]
Strict positivity of \(W\) makes this exact even on actual bare-zero fibers. Since \(\Gamma\)-Hermiticity makes the fixed-chirality compression \(T=P A_J^{-1}P\) Hermitian, in source space
\[
 T=T_0+B,\qquad T_0=PR_WP,\qquad
 B=P A_J^{-*}(1-D)^\dagger WR_W(1-D)A_J^{-1}P\ge0,\qquad
 \tfrac12 I_P\le T_0\le I_P
\]
for the unit exponential mask. These are quaternionic-compatible source matrices. This gives a cutoff-independent positive lower on \(T\), improving the fixed-cutoff \(j_N\) bound used for divergence. In particular the actual \(p_J\) vacuum-contact mass cannot hide in a vanishing \(e_2(T)\).

Writing \(r_{\mathbb H}=\operatorname{rank}_{\mathbb C}P/2\ge2\) and using the real quaternionic trace \(\operatorname{tr}_{\mathbb H}=\operatorname{Tr}_{\mathbb C}/2\) on these matrices, exact polarized elementary expansion gives
\[
 e_2(T)=e_2(T_0)
  +\operatorname{tr}_{\mathbb H}[(\operatorname{tr}_{\mathbb H}(T_0)I-T_0)B]
  +e_2(B).
\]
Each term is nonnegative; the first is bounded above and below by constants depending only on source rank, and the middle term lies between \((r_{\mathbb H}-1)\operatorname{tr}_{\mathbb H}B/2\) and \((r_{\mathbb H}-1)\operatorname{tr}_{\mathbb H}B\). Therefore the original auxiliary quartic pressure is, up to rank-only constants, the sum of three true nonnegative rooted integrals:
\[
 \frac1{Z_0}\int G_J\,d\mu_g
 \asymp_{r_{\mathbb H}}
 \frac1{Z_0}\int p_J\bigl[1+\operatorname{tr}_{\mathbb H}B+e_2(B)\bigr]\,d\mu_g.
\]
This holds on any measurable restriction of the original gauge integral. A bound for this **estimating** quartic necessarily bounds the original positive local contact \(p_J\) normalizer as well as a same-history marked first response and a two-line response. It does not say the outgoing charged word must be large when this estimating envelope is large, because the true cut comparison is one-sided. No spike or exact-zero fiber has been omitted.

# Local composite sources in the fixed-depth October history

Use the complete original compact histories, normalized October and W5 kernels, signed mass interval and thermal seam of [the fixed-depth composition][history]. Fix the depth \(k\) and a real retained field \(V\) with intrinsic curvature \(\delta\le A g\), where \(A\) is fixed. Let \(\chi_{\rm out}\) be the terminal Majorana generator and \(\lambda\) the original fine one. The original gauge curvature, clover normalization and source factors are kept.

At each fine site allow a uniformly bounded number of labelled odd source insertions \(P_\ell(U,\lambda)\) of fixed spatial range and fixed Grassmann degree. The coefficients are finite sums of compact link products with the specified powers of \(g\), possibly including original clovers or the dimensionless Wilson force. More generally the estimate below requires only the explicit local growth bound (1). Introduce an independent odd mark \(\eta_\ell\) for each insertion, with the full source factor \(1+\eta_\ell P_\ell\). The factors commute because they have even total parity, and \((\eta_\ell P_\ell)^2=0\).

## Local coefficient budgets and the all-degree logarithm

Write \(U=E(V)\exp(iu\cdot\sigma/2)\) in the nested forest chart and \(u=v+gT_n^{\rm g}\phi\), as in the history proof. Every fine plaquette of \(E(V)\) is identity or a single terminal plaquette, and \(\|v\|_\infty=O_k(\delta)\). A difference of two finite unitary products is a sum of bounded surrounding factors times a changed factor. The exponential links are Lipschitz on their real compact principal domains. Thus for the full original compact histories, not just smooth tags,
\[
 \|U_p-I\|\le C_k g\left(1+\sum_{x\in X_p}|\phi_x|\right).
\]
Here \(X_p\) is the declared terminal-cell neighborhood including the finite whitening range; the constant may depend on \(A\). Each clover is the finite sum of the original anti-Hermitian plaquette differences based at the same fine site. Hence its norm obeys the same bound. The Wilson force in [the original Ward identity][ward], equations (6)–(7), is a finite sum of conjugated plaquette insertions. Each trace can be written using \(U_p-I\) since \(\operatorname{tr}T_a=0\). It obeys the same bound. Covariant differences of clovers and bounded link transporters preserve this estimate with their complete neighborhoods.

Make the exact finite polynomial Berezin substitution \(\psi=T_n\lambda_f+s_n(\chi_{\rm out})\) of the history proof. The reference polynomial row and column bounds permit every local coefficient to be estimated in the complete absolute norm at internal radius one and retained radius two. All orbit Haar factors, spin seam signs and canonical source endpoint rotations are included. A term with \(r_\ell\) clover or force factors and explicit prefactor \(g^{a_\ell}\) has a pointwise bound of the form
\[
 \|P_\ell(U,T_n\lambda_f+s_n)\|_{1,2}
     \le C_\ell g^{p_\ell}
         \left(1+\sum_{x\in X_\ell}|\phi_x|\right)^{r_\ell},
 \qquad p_\ell=r_\ell+a_\ell.                                 \tag{1}
\]
One can use the least \(p_\ell\) of a finite sum of differently scaled terms and the largest degree in its \(\phi\)-bound. A compact bounded term without curvature factors has \(r_\ell=0\). The declared \(X_\ell\) includes its mark, every source endpoint, gauge and orbit variables and the entire whitening neighborhoods, padded by connecting paths. Its radius is fixed after the finite degree is chosen. Counts per terminal cell are bounded polynomially in that degree at fixed \(k\).

Use the weighted **coefficient norm** at \(\eta_\ell\)-radius \(\rho g^{-p_\ell}\), keeping \(1+\eta_\ell P_\ell\) itself unchanged. On a good support, the norm of its increment is at most \(C_\ell\rho(1+|X_\ell|r)^{r_\ell}\), where \(r\) is the good threshold. This is weak for small positive \(\rho\). Retain the entire factor for every label touching a bad center. For \(s\ge0\) and any \(\epsilon>0\),
\[
 \log(1+\rho C_\ell(1+s)^{r_\ell})
 \le\epsilon s^2+\log(1+\rho C_{\ell,\epsilon}),\qquad
 C_{\ell,\epsilon}=\sup_{s\ge0} C_\ell(1+s)^{r_\ell}e^{-\epsilon s^2}.
\]
Use \(s=\sum_{x\in X_\ell}|\phi_x|\) and Cauchy–Schwarz on its fixed support. The supports touching a bad center all lie in its collar. Their overlap multiplicities are bounded independently of volume. Consequently the product of complete source factors retained in a bad collar costs at most
\[
 \exp\!\left(\frac{\alpha}{4}\sum_{x\in\Gamma_B}|\phi_x|^2
                      +|\Gamma_B|\right)
\]
by choosing \(\epsilon\) to pay the multiplicity first and reducing \(\rho\) for the collar constant. Here \(\alpha\) is a lower gauge exponent from the gauge-relative proof. Reserve these terms when choosing the threshold, along with any terminal Pauli marks that are kept. The reserve changes the threshold only by a polynomial cost in the degree and fixed support sizes. Choose all weak radii after fixing the degree and threshold. The exact bad and weak grouping of the history proof then applies in the larger coefficient algebra at these radii, with its normalized onsite contraction. In particular the complete logarithm normalized by its actual zero-source scalar has an exponentially weighted, connected rooted bound at terminal radius two and at all these composite source radii and terminal coarse Taylor radius proportional to \(g\), simultaneously with the original linear sources at their positive radius. Original order, overlap and contacts remain in the exact polynomial. No rough Majorana inverse is used.

For a finite family of even local insertions satisfying (1), one can use distinct commuting marks in the coefficient algebra truncated by \(t_\ell^2=0\), with factors \(1+t_\ell P_\ell\). The same submultiplicative norm and bound apply. The resulting log coefficients are their connected correlations; exponentiating, or taking moments by the finite coefficient identities, recovers vacuum and lower-degree factorizations. This includes a local mass mark \(\lambda(y)^TC\lambda(y)/2\) and even contact polynomials of the original identity. It is not an assertion of analyticity in an arbitrary unbounded bosonic source coupled through a full ordinary exponential. For the canonical mass itself a uniform complex disk follows as in [PR 193][correction]. Uniform fixed mass derivative bounds for mass-analytic composite coefficients follow by Cauchy at a smaller disk.

## Original separated Ward source insertions

In lattice normalization, the original \(S_\mu,T_\mu\) and the curvature–gluino probe \(\chi_{\rm Ward}=\gamma(F)\lambda\) each have \(p_\ell=1\). Finite point-split shifts and central derivatives retain that power. The original mass-independent defect \(B_0\) from [the original Ward identity][ward] consists of the product, Bianchi and force residuals, the clover times the Wilson term, and its complete point-split three-gluino term. The first terms each use a clover or Wilson force. The three-gluino coefficient has an explicit \(g^2\) multiplying compact link derivatives of the Wilson matrix, so the sum has \(p_\ell=1\) for \(g\le1\). The term \(m\chi_{\rm Ward}\) satisfies the same bound on the signed interval. Each of these assertions uses the full original spinor and link support. For a convention with \(S_\mu/g\) or another explicit prefactor, use the corresponding changed \(p_\ell\); the original coupling factors are not discarded.

Set \(\chi_{\rm out}=0\). The single odd insertion expectations vanish by fermion parity. Thus each signed, normalized ordered two-point coefficient is the same degree-two coefficient in the logarithm, up to the sign of the fixed order of its external marks. Every connected atom contributing to that coefficient includes both insertion supports. The two radii in (1) and the connected rooting bound give
\[
 |\langle P_\ell P_{\ell'}\rangle_{V,\chi_{\rm out}=0}|
 \le C g^{p_\ell+p_{\ell'}} e^{-c\,d_k(\ell,\ell')}.
\]
Here \(d_k\) is the distance of the fine anchors in terminal-cell units, with a fixed-radius adjustment to include point splitting. This controls the separated Ward amplitudes with their anchored spatial sums by
\[
 C_k g^2 e^{-c_k\min(t,N-t)/3^k}
\]
in the unrescaled original lattice convention. Indeed an anchor at time \(0\) and a point on the time slice \(t\) have that minimum temporal displacement, and either the rooted sum over its labelled coefficients or the remaining exponential spatial sum pays all spatial positions. Signs and mass derivatives of each original ordered coefficient use the same estimate. The normalized expectation here fixes the terminal gauge field and the terminal Majorana value. Ward variations of that conditional functional also act on the pin factors. These estimates do not give a lower bound for the signed Ward mixing determinant, do not identify this scalar ratio with the physical mass condition, and do not provide the unconditioned source or continuum limit estimates.

## Leading two-point coefficient at the terminal identity

At \(V=I\) the gauge-only stationary history is identity and \(\mathbb E_{\rm g}w=0\). Let \(P\) and \(Q\) be two of the original one-curvature odd insertions, with their stipulated source order. Write \(P_i=\partial_iP(0)\), \(Q_j=\partial_jQ(0)\) for their exact fine angle derivatives of the curvature-linear part. Their coefficients vanish at the stationary history, apart from any explicit \(O(g^2)\) terms such as the cubic part of \(B_0\). The actual same-sea amplitudes have the leading coefficient
\[
 \langle P Q\rangle_{I,\chi_{\rm out}=0}
     =g^2\sum_{i,j}K_{ij}\langle P_i Q_j\rangle_{*,0}
            +O_k\bigl(g^3e^{-c d_k(P,Q)}\bigr).                    \tag{2}
\]
Here \(K\) is the actual smooth gauge history inverse Hessian at identity, and \(\langle\cdot\rangle_{*,0}\) is the deterministic pinned internal Berezin functional at that history with zero terminal source. All operators are at the original lattice normalization.

To prove (2), use the commuting \(h\) multiplying the complete fermionic deviations from the reference as in [PR 193][correction]. Keep its coefficient norm at \(c/g\) simultaneously with the two composite radii \(\rho/g\). The linear-in-\(|\phi|\) bad cost for \(h\) and the polynomial bad source cost each use a smaller fixed fraction of the same quadratic reserve. The positive \(h\)-degree part of the connected degree-two source coefficient is bounded by \(O(g^3e^{-c d_k})\) when evaluated at \(h=1\). At \(h=0\) the gauge-only law and deterministic internal Berezin functional factor. Local Taylor expansion gives \(P=\sum_i w_i P_i+O(\|w\|_{\rm loc}^2+g^2)\), and the same at \(Q\), with the bound valid throughout the compact chart by using the fixed threshold on its complement. The gauge moments of [PR 193][correction] give
\(\mathbb E_{\rm g} w_iw_j=g^2K_{ij}+O(g^3e^{-c d_k(i,j)})\); a remainder paired with a linear factor or another remainder is \(O(g^3)\) by the uniform moments. Each deterministic expectation of odd local monomials on the two supports has a crossed covariance, with exponential decay from the gapped reference inverse. This also pays the distances in the remainder. The explicit point-split cubic term of \(B_0\) enters at \(O(g^3e^{-c d_k})\) when paired with a one-curvature probe; its full coefficients have already been included. Equation (2) is an absolute local comparison, with no assertion of a nonzero signed Ward determinant.

Human operator liukn-thp. OpenAI Codex derived and separately reviewed the curvature scaling, exact local source factors and original conditional Ward insertions. Wilson–Majorana work under [Issue 119][issue] and [Stage 45][stage], from main 1393f147044ca7e3357b55e805cbdd4beca172c6. The canonical score is 40/100.

[history]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/189
[correction]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/193
[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage30_20261124/wilson/ward/current_and_ward.md

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/119
[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72

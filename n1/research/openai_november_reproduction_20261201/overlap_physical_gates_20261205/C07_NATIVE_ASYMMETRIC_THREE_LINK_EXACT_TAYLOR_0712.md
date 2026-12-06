# C07 native transverse Taylor coefficient on an asymmetric three-link exterior

## Fixed real exterior and genuinely unchanged terminal

Use the literal projected \(F_{12}+iF_{13}\) curvature–gluino pair, including the physical spatial sum, original time smears, same spin vector \(u\) in the polarized grade, and the right \(\gamma_0\) after the original Majorana conversion. Choose three separate time slices where (respectively) only the first mark is nonzero, only the second mark is nonzero, and neither mark is nonzero. In directions 2, 3 and 1 respectively place one selected link on an intercell boundary of the original \(b=3^k\) terminal cube. The temporal separations can be chosen at least two native lattice spacings at all sufficiently large cutoffs for the separated fixed supports. Every other link is identity. At even spatial extent \(L\) divisible by \(b\), this is an actual noncommuting cap field: the two exterior links carry \(A(t)=\sqrt{1-t^2}+t a\) and \(B(s)=\sqrt{1-s^2}+s b_0\) for orthogonal unit imaginary quaternions; the third carries \(q=\sqrt{1-r^2}+r\xi\). Common time separation ensures no shared plaquette, so the mutable staple direction is exactly identity (and the plaquette collar is strict at small angles). Write \(c=a\times b_0\). The two exterior link matrices do not commute for \(ts\ne0\).

All true canonical terminal paths stay within their cell. Therefore on this entire chart \(Q_U=Q_0\), \(P_U=P_0\), and every contact derivative of \(P_U\) is exactly zero, not suppressed or omitted. The time seam remains AP. No signed source has been frozen: its independence of the third coordinate follows from the actual curvature marks and the disjoint supports. The original \(\gamma_0\) insertion is retained.

This geometry removes the previous combined spatial half-turn/color argument. Any spatial signed-coordinate permutation preserving the three separately time-labeled bonds has to preserve each of their unoriented coordinate directions, so is a diagonal sign change followed by a translation. If coordinate \(j\) is reflected, twice the \(j\)-coordinate of every fixed bond midpoint must equal the same translation modulo \(L\); the bond in direction \(j\) has odd twice-midpoint there and the other two have even twice-midpoint. Since \(L\) is even, no such reflection exists. A remaining translation fixing the labeled bonds is identity. This rules out that specific *spatial lattice* obstruction, not time symmetries that would require an additional symmetry of the marked time smears.

## Literal source rows (including their genuine spatial shape)

For an isolated direction \(j=2\) or \(3\) link at \(z\), each of the two adjacent \(1j\)-plaquettes has one selected link. A based leaf at any corner is \(A\) or \(A^{-1}\), with orientation determining the sign; transports contain only powers of \(A\), so they do not rotate its axis. The two common vertices cancel. Up to the common fixed clover and physical smear normalization and a consistent orientation,
\[
 \zeta_{j,z}=\delta_{z-\hat 1}+\delta_{z-\hat1+\hat j}
           -\delta_{z+\hat1}-\delta_{z+\hat1+\hat j}.
\]
This is not a spatially constant source. Write \(f(t)=t\,a\otimes f_*\), \(g(s)=s\,b_0\otimes g_*\) for the exact literal rows, where \(f_*\) is the original time weight at the first link times \(\zeta_{2,z_-}\otimes u\), and \(g_*\) the corresponding weight times \(i\,\zeta_{3,z_+}\otimes u\) in the \(F_{12}+i F_{13}\) convention (keep any common original sign/charge phase in these vectors). The formula holds at finite angles, since the anti-Hermitian part of one quaternion is precisely linear in its imaginary component, and each sourced loop has only that one varied link. The mutable bond is outside both time smears and affects neither row.

## Exact original AP coefficient

Let \(X_0=V_0\Sigma\) be the free Wilson polar decomposition on the full site/spin space with the original AP seam, and \(D_{m,0}=mI+(1-m)(I+V_0)/2\) at the prescribed mass. Set \(F_0=D_{m,0}+\tau P_0\) using the **original** terminal parameter; all three are tensored with identity on color. The derivative of the true Wilson kernel in the \(r\)-direction of the single mutable link is \(J_\xi\otimes W_e\), with \(J_\xi y=\xi\times y\). The factor from differentiating the adjoint of the true fundamental quaternion is included in \(W_e\) (rotation angle \(2r\) to first order). In one common Wilson convention, forward term \(-(1-\gamma_1)S_1^+/2\) and backward term \(-(1+\gamma_1)S_1^-/2\), it is \(W_e=-(1-\gamma_1)|z\rangle\langle z+\hat1|+(1+\gamma_1)|z+\hat1\rangle\langle z|\); for the repository orientation use the actual corresponding row of \(\partial X\).

Differentiating \(V^\dagger V=I\) and \(X=V\Sigma\) gives \(\Sigma Z+Z\Sigma=V^\dagger\delta X-\delta X^\dagger V\), \(Z=V^\dagger\delta V\). Therefore \(\delta D_m=J_\xi\otimes L_e\), with
\[
 L_e=\frac{1-m}{2}\,V_0\,
  \mathfrak S_\Sigma^{-1}(V_0^\dagger W_e+W_e^\dagger V_0),\qquad
 \mathfrak S_\Sigma(H)=\Sigma H+H\Sigma.
\]
The plus sign is required by \(J_\xi^\dagger=-J_\xi\). The Sylvester inverse is exact: on the original AP momenta it divides each matrix tile by \(\Sigma(p)+\Sigma(p')\) when these are the free positive scalar Wilson norms. In particular no interaction sign discretization or one-path truncation is required. Do not diagonalize \(F_0\) by full translations unless the actual terminal is translation-invariant; its true inverse is in the formula.

The ground reader \(f^*F_0^{-1}\gamma_0 g\) is zero by \(a\cdot b_0=0\). At the flat reference the derivatives of the Pfaffian, real central collar and Wilson scalar give no mixed \(tsr\) contribution: their possible linear term multiplies that zero ground reader; the Pf derivative itself also has zero color trace. The unique coefficient of \(tsr\) is thus the single derivative of the actual inverse. With \(a^\mathsf T J_\xi b_0=-c\cdot\xi\), the two minus signs (one from the inverse derivative) give the exact coefficient
\[
 [tsr]\ \bigl(\text{raw ordered mark}\bigr)
 =\mathrm{Pf}(CF_0)\,\mathcal W_0\ (c\cdot\xi)\,
        \operatorname{Re}\bigl(f_*^\dagger F_0^{-1}L_eF_0^{-1}\gamma_0g_*\bigr).
\]
Here \(\mathrm{Pf}(CF_0)\) means the Pfaffian on the full color space, and \(\mathcal W_0\) the original flat Wilson/collar scalar (no change to signed normalization). Any conditional normalizer independent of \(\xi\) simply divides this coefficient by its positive flat value because the lower mixed reader is zero. Angular integration against \(\xi\cdot c\) multiplies the displayed scalar by \(1/3\) for probability Haar on \(S^2\). The coefficient is for small \(r\) (actual angles near identity), not the full signed profile on an arbitrary shell. It includes all seam images, full terminal, four-leaf rows, and physical microscopic mass. The real contraction has not been proved nonzero. The checker verifies geometry, actual isolated-link clover stencil, color signs and polar Sylvester identity; it is not an evaluation of that AP contraction or a scientific score.


## Original-terminal, linear-volume certificate for this coefficient

This contraction can be certified without forming a dense two-momentum table or replacing \(P_0\) by the identity. At the native free Wilson mass \(-1\), with \(x_\mu=1-\cos p_\mu\),
\[
 \Sigma(p)^2=(\textstyle\sum_\mu x_\mu-1)^2+\sum_\mu\sin^2p_\mu
 =1+2\sum_{\mu<\nu}x_\mu x_\nu,\qquad 1\le\Sigma(p)\le7 .
\]
Set \(B=4I-\Sigma\) and \(\mathcal T(H)=(BH+HB)/8\), so \(\|\mathcal T\|_{\mathrm{op}\to\mathrm{op}}\le 3/4\), including noncommuting matrices. Then the **exact** inverse is \(\mathfrak S_\Sigma^{-1}(Y)=\tfrac18\sum_{k\ge0}\mathcal T^k(Y)\) and the first \(K\) terms have operator error at most \(\|Y\|(3/4)^K/2\). In the reader error this is multiplied only by \((1-m)\|(F_0^{-1})^* f_*\|\|F_0^{-1}\gamma_0g_*\|/2\). On the original static free fiber the localized endpoint inverse is \(O(1)\) as proved in X3_NATIVE_STATIC_AP_TERMINAL_THERMAL_FIBER_0642.md; the two isolated-link four-leaf combinations retain that property, after their literal smear factors. This is an absolute a-posteriori error; compare it with the computed signed coefficient at the prescribed parameters, not with a spectral norm proxy.

For each truncated term,
\[
 \mathcal T^k(Y)=8^{-k}\sum_{j=0}^k\binom{k}{j} B^jYB^{k-j},
 \qquad Y=V_0^\dagger W_e+W_e^\dagger V_0 .
\]
The two parts of \(Y\) use the actual rank-\(\le8\) link operator \(W_e\). Precompute the two endpoint fields after the exact original \(F_0\) inverses; each \(B^j\) or \(V_0B^j\) part uses only the values of these fields at the two link ends, computed by one momentum sweep for all powers \(j<K\). The finite contraction therefore costs \(O(K N^4+K^2)\) scalar fixed-spin operations after the terminal endpoint solves rather than \(O(N^8)\).

The endpoint solves themselves can use the exact coarse Bloch decomposition when all periodic lengths and the AP temporal length are divisible by the original cell side \(b\). At strictly flat links the terminal coisometry \(Q_0\) averages its \(b^4\) internal sites with coefficient \(b^{-2}\). Between normalized fine and coarse momentum states the matrix coefficient is zero except at \(q=bp\bmod2\pi\), including the AP half-integer time shift, and equals \(w_b(p)=b^{-4}\sum_{r\in\{0,\ldots,b-1\}^4}e^{ipr}\) there. With \(G_p=D_{m,0}(p)^{-1}\), the exact Woodbury denominator has one \(4\times4\) spin block \(I+\tau\sum_{p:\,bp=q}|w_b(p)|^2G_p\) per coarse momentum. A single fine momentum pass assembles all these blocks; the exact original detector is retained and their accretive inverse has norm at most one. This description is a certificate algorithm with a quantitative error, not a claim that any original signed witness has yet passed it.


**Which exact spin terms can survive.** With real AP position shift matrices and real link coefficients, all free overlap, terminal, and displayed differentiated operators are in the real Euclidean Clifford algebra on the spin factor (their Fourier expressions may be complex, but the original position-space coefficients in that real algebra are real). Let \(M_{\rm spin}\) be the \(4\times4\) spin matrix after contracting the two real scalar stencils, including the right \(\gamma_0\) and before multiplying the right \(F_{13}\) phase by \(i\). The unit spin \(u\) satisfies \(A u=i u,\ B_0 u=i u\), where \(A=\gamma_0\gamma_1,\ B_0=\gamma_2\gamma_3\). These two commuting involutions after multiplication by \(-i\) yield \(u u^\dagger=(I-iA)(I-iB_0)/4\). Thus
\[
 \operatorname{Re}(i u^\dagger M_{\rm spin}u)
 =\tfrac14\operatorname{Tr}[(A+B_0)M_{\rm spin}]
 =-m_{01}-m_{23}
\]
for the real Clifford coefficients \(m_{01},m_{23}\) in increasing-index order. Scalar, pseudoscalar and all other spin contributions cancel identically in this actual mixed directional chart. This is a reduction, not a proof that the two remaining literal coefficients have either sign.

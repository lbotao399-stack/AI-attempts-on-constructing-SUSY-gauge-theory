# An actual physical two-label coefficient Ward identity and its first quantum composite benchmark

December 28, 2026. Research-only. This is a separated-product coefficient theorem in the original selected Common scheme, not a claim that an arbitrary coinciding-source prescription, or the full physical quantum differential, equals the twisted polynomial prescription.

## 1. Inputs and the one remaining elementary gate

Immutable original inputs: Symmetry blob 3d37f7dc1b91786a7556e9a66f32785911267f97, Theorems 2–4, including the exact graded Ward action on words and the moving map I_q; Expansion d30933e9051322c756825cefb24e514532ac7276 Theorem 2(3), Proposition 3 and (26), including the original finite separating Gram and all nonconstant Wick graphs; Columns 0af3494e8e99bbc22130965f8848da43fbe0af50 (8), as explicitly used in Expansion Proposition 2; Short 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2; LLC v2 source commit f927e3492c1c8b730026041478fcc8ab62741a4a main.tex blob 03cf6561b8a6c42e03b77ed6a5c686c1da0d7363, eq-A-16, eq-Qnzero, eq-2-16 and the marked differential derivation property. Work in the actual selected e=0 continuum satisfying the antecedents of these primary theorems. No gauge fixing or undivided Pfaffian inverse is introduced.

Use \(\mathscr V_w\) for the physical finite (centered) quotient and the actual moving quotient \(I_q^{-1}\mathscr V_w\). All inclusions between the needed finite weights are in the SAME reference, as allowed in Symmetry. Fix the mirror and phase of the selected charge once, and write the dimensionless action
\[
D_q=e^{-i\vartheta_q}a_q^{1/2}I_q^{-1}\mathsf Q_- I_q.
\]
Use the literal corresponding mirror if the physical convention is the opposite one. For a thin source at z, denote by \(\Phi_q(c;\varphi,z)\) the original centered moving field in Expansion Theorem 2. Its profile is the unnormalized \(\varphi((x-z)/a_q)\); equivalently its fixed reference field coefficient is \(a_q^4 I_q c\) with the normalized profile. Thus the exact dimensionless Ward action is \(\Phi_q(D_qc;\varphi,z)\), including every derivative-profile slot.

The physical input \(u_q\) is the actually normalized same-handed highest curvature square O, in the actual moving reference; its free limit is u = b·b in the agreed LLC map \(F_0\). Denote by \(g_q\) the original canonical leading running coupling (in the signed bridge units \(g_q^2=4/\beta_q\)); it is not the independent formal loop parameter \(\hbar\). For the benchmark in §4 the only additional elementary weak input is the precise actual statement
\[
 u_q\longrightarrow u,\qquad
 F_0(D_q u_q/g_q^2)\longrightarrow C_1
 =\frac{C_A}{32\pi^2}\partial_{+\dot a}b_D\partial_+{}^{\dot a}c^D,\quad C_A=2 .
 \tag{1}
\]
The target units absorb the literal leading field conversion of the signed elementary curvature bridge (#1187). If that bridge is retained in raw native units, its coefficient must be converted with the same \(F_0\), actual charge phase and original relative current normalization, not replaced by the target coefficient. In particular a bare scalar leading factor, or the free-limit \(D_qu_q\to0\) alone, does not establish (1). This note does not discharge that elementary native signed weak gate.

## 2. Complete moving coefficient identity

For fixed disjoint smooth profiles \(\varphi_1,\varphi_2\) and \(\int\psi=1\), let
\(B_{q,w}(c,d)\) be the actual Expansion Theorem 2 coefficient, order w, of the complete centered ordered product of the two thin fields. It is the finite numerical expansion vector with the original scalar records restored and then the full vacuum value subtracted, not a new raw coincident polynomial. There is no restriction to one raw tensor alias or to a single field weight inside the output: all eligible \(w'\le w\), derivative profiles, mixing and null quotient are retained. The first expansion error between any fixed external separated word is bounded by
\[
 C\|c\|\|d\| M_{0,q}^{-(w+1)+3\epsilon}.
\]
Constants are uniform for bounded c,d by finite multilinearity on a fixed list. Original support and profiles are unchanged.

Even if neither input is quantum closed, the actual separated Ward identity gives
\[
\begin{split}
 D_q B_{q,w}(c,d)
 &= B_{q,w+1/2}(D_qc,d)
 +(-1)^{|c|}B_{q,w+1/2}(c,D_qd)+\mathcal E_q,\\
 \|\mathcal E_q\|_{\rm mov}
 &\le C a_q^{1-4\epsilon}
    [\|c\|\|d\|+\|D_q c\|\|d\|+\|c\|\|D_q d\|] .
 \tag{2}
\end{split}
\]
Here w has the parity of the product, and the two right output lists include all weights through w+1/2. The norm is the actual free-complement moving quotient norm; (2) can be stated in the actual inverse coordinates modulo its null graph. The independent charge phase has norm one.

**Proof.** Fix the actual finite separating tests for the output order w+1/2 (Expansion (26)); use their original fixed center smears \(g_j\) and exterior words \(W_j\), with a positive margin. Ward identities move \(\mathsf Q_-\) from the two-label remainder onto \(\mathsf Q_-W_j\), a finite sum of fixed smooth separated words. No differentiation of the error and no coincident current insertion is used. Multiply by \(a_q^{1/2}e^{-i\vartheta_q}\). The resulting physical pairing error is \(O(a_q^{w+3/2-3\epsilon}\|c\|\|d\|)\). Expand the two actual differentiated products separately to order w+1/2; their errors are \(O(a_q^{w+3/2-3\epsilon})\) times the corresponding norms. Vacuum/identity bookkeeping is exact: the first product was centered by its full original vacuum number, the charge kills the unit, and the vacuum Ward identity gives zero mean for its graded variation. The separate expansions likewise subtract their OWN full vacuum values; their signed sum restores precisely the Ward zero. Nothing assumes that the unsubtracted original scalar records vanish.

The difference of all three local vectors is a field with fixed reference coefficient \(a_q^4I_q\mathcal E_q\). Its profile in each center-smear test is the convolution of \(g_j\) with the same normalized shrinking \(\psi\), including literal derivative-profile entries. That finite matrix converges to the actual nonsingular fixed Gram, by smooth test continuity; the fixed quotient inverse stays bounded. This controls the fixed physical norm by the pairing errors. By Columns (8), used in the proof of Expansion Proposition 2, the inverse \(I_q^{-1}\) in weight \(w+1/2\) has norm at most \(C a_q^{-(w+1/2-4+\epsilon)}\). Applying the extra \(a_q^{-4}\) gives (2). Null graphs are transported through the exact quotient; uniform free-complement comparison follows from Symmetry Theorem 3, not from discarding raw null stencils. This proves the asserted bound on the original coefficient output, independent of arbitrary representative choices up to that error.

For \(w=8\), output order is \(17/2\). No other assumption about the weak quantum action on weight-eight fields is used. On the prescribed asymptotically free trajectory \(\log M_{0,q}\ge c x_q\), with \(g_q^2\) inverse polynomial in \(x_q\) in these leading canonical units. For fixed sufficiently small \(\epsilon\), \(a_q^{1-4\epsilon}/g_q^2\to0\). The original inverse power of a is not paid by a claim of small weak grade.

## 3. Free complete coefficient on this particular channel

For u and \(C_1\) the uncontracted curvature fields are of the same duality, and the spin letter in \(C_1\) has no spin partner in u. The equal-duality free curvature two-point kernel is a contact: its momentum-space tensor is independent of momentum, from the two curl factors contracted with \(1/p^2\); the longitudinal term is killed. Derivatives remain contacts. This is exactly why the same-handed separated test in the signed elementary bridge had zero curvature contractions. The present profiles have disjoint closed supports, so such a Wick line is zero, not merely small. Thus the free Wick expansion of uu at order 8 has only the no-line word u²; that of each \(C_1u\) or \(uC_1\) at order 17/2 has only its no-line word. Taylor derivatives of these no-line words increase the indicated total weight and do not enter these orders. The output profile moment map \(\mu_\psi^{-1}\) acts trivially on these top no-line words since \(\int\psi=1\).

Expansion Theorem 2 gives actual moving B_{q,w} convergence to the complete free Wick coefficient with error \(P_q^C R^{-1/2}=o(1)\). In particular it applies to \(u_q\) and, conditional on (1), to the bounded \(D_q u_q/g_q^2\). It is not necessary to strengthen its generic free comparison to \(o(g_q^2)\).

## 4. First quantum composite action in the original separated coefficient convention

Set \(U_{2,q}=B_{q,8}(u_q,u_q)\). Equations (1)–(3) imply
\[
 F_0 U_{2,q}\longrightarrow u^2,\qquad
 F_0(D_q U_{2,q}/g_q^2)\longrightarrow 2u C_1
 =\frac{u}{8\pi^2}\partial_{+\dot a}b_D\partial_+{}^{\dot a}c^D .
 \tag{3}
\]
All of the lower physical coordinate contributions and possible grade-one scheme shifts of \(U_{2,q}\) are part of its original moving coefficient definition. This is a derived composite first-quantum variation from the elementary actual signed bridge, with no new higher-order native marked estimate. In (3), \(F_0\) denotes the applicable actual leading free-coordinate comparison on these moving quotients; the formula is projected to the declared relative classical BF chamber after that comparison.

The result is NOT the raw untuned polynomial representative \(u^2\) at every order. In LLC conventions the corrected appendix-A calculation and the exact marked derivation give
\[
 Q_1(u^2)+Q_0m_1(u,u)=2uQ_1u.
 \tag{4}
\]
Indeed \(Q_0u=0\); both inputs are even. The fixed formal first product correction is
\(m_1(u,u)=-g/(16\pi^2)\epsilon_{XYZ}(\partial b_X)(\partial b_Y)b_Z\), with the exact dotted contraction stated in the corrected reference note. Write \(Q_1u=g^2 C_1\). Thus the difference between the derivative of the raw LLC representative and that of the formal marked representative \(u\star u\) is precisely a classical \(Q_0\)-image, not a mysterious independent first-lift coefficient. Equation (3) matches the derivative of the latter at its first quantum order with the declared leading physical g conversion, or the same class modulo this explicit image.

Equation (3) is a genuinely nonzero actual composite-channel benchmark conditional on the precise elementary gate: the Cartan restriction of \(2uC_1\) is a nonzero polynomial in independent jet letters, so it is not a relative classical \(Q_0\)-image. Neither a raw-cochain equality in a different contact convention nor a surviving d2 class follows. In particular the order-\(g_q^2\) physical coordinate correction of \(U_{2,q}\) itself has NOT been identified with \(m_1\), and the classical comparison could require further finite contact homotopies. No arbitrary coincident product, all-loop matching, exact NP equality, E12.2 grade or unproved elementary coefficient is claimed.

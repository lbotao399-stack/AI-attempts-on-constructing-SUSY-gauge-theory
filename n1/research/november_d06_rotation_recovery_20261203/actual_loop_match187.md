# R187: closed-adjoint matching of the actual compensated Wilson source and its two contacts

D06 / Issue #300, evidence PR #303, original Wilson–Majorana AP/P.
Human operator Renko6626, native ChatGPT Astra.
Parent b8549ce12f35b496e53fb6f3646678a782c44a1b;
observed main d65fb0c241e1230ee64617846ee531ca4fd7ebfd;
frozen D06 496b64b7c802cf87e13431a8b22630ea45a352a2.
Use [R186](nonzero_signed_compensation186.md), the actual
[R181 first moment](first_moment_signed_ibp181.md), and the
original signed finite point-roster [#528 theorem][patch].
No transfer to physical growing reads or all-AP spin.

**Result.** For the actual \(H^3\) raw-minus-compensated first
moment and each fixed real closed-adjoint word reader pair \(F_1,F_2\),
construct explicit local real closed-adjoint loop polynomials
\(M,C_1^{\rm loop},C_2^{\rm loop}\).
The actual Haar divergence differs from \(M\) by at least three
true face chords; the two actual gauge-motion derivatives
\(Y_\Delta F_i\) differ from \(C_i^{\rm loop}\) by at least five.
For admissible fixed rosters in #528's original signed regime,
the **unsubtracted** actual normalized cumulant
has precisely the following predictor and error:
\[
\begin{split}
 X_{\Delta} &= \beta^4 \kappa_P(O_\Delta,F_1,F_2),\qquad
 S_i=\beta(F_i-F_i^{flat}),\\
 X_{\rm loop} &= 8\kappa_P(\beta M,S_1,S_2)
        +8\operatorname{Cov}_P(\beta^2 C_1^{\rm loop},S_2)
        +8\operatorname{Cov}_P(S_1,\beta^2 C_2^{\rm loop}),\\
 X_\Delta-X_{\rm loop}&=o(\beta^{-1/2}).                            \tag{1}
\end{split}
\]
Every term uses true original signed centering and the same original
denominator. If working with the exactly contact-subtracted \(X_\Delta\),
keep only the first predictor instead. This is a decomposition
of the original statistic, **not** a proposed change of physical
counterterm, reader, or normalization. The half-power improvement
uses vanishing of the full leading Gaussian *odd* correction, not a
new quantitative rate in #528. No \(O(\beta^{-1})\) error is inferred.
See [time-band version](matched_residual_time187.md) for the exact
fixed-width temporal summability consequences.

## 1. Matching primitives in true rooted color units

A chord is \(Q-1\) for a genuine oriented fundamental plaquette,
possibly parallel transported to a stated root, or its conjugate.
We count actual products of such chords in a bounded stencil
\(\mathcal I_{\ge k}\); no Taylor assumption that all field links
are near 1 is made. All bounds below use fixed supports, a fixed
real polynomial \(R_M\) in the covariant Hodge Laplacian with
bounded coefficients, one physical emitted link \(e=(x,\mu)\)
and bounded local profile as in R181/R186. The root paths may be
chosen as in the actual stencils. The coupling domain is that of
#528: \(N\ge36,\ 4\le\beta\le B_0\log N,\ \beta\to\infty\),
real \(m\in J\Subset(-1,\infty)\); ultimately \(N\) exceeds all
fixed word lengths. The displayed identities themselves are
finite-field identities whenever the invoked paths are
contractible after lifting a torus path.

For genuinely rebased quaternion faces \(P=(p_0,p)\) and
\(Q=(q_0,q)\), \(B_P=p/4\) in imaginary quaternion units, the
same \(\langle X,Y\rangle=-2\operatorname{Tr}_f(XY)\) as R186
is \(4X\cdot Y\) in those units. Define
\[
 \mathcal G(P,Q)=\{\operatorname{Tr}_{Ad}(PQ^{-1})-
                          \operatorname{Tr}_{Ad}(PQ)\}/64 .
\]
The real parts of \(PQ^{-1}\) and \(PQ\) are
\(p_0q_0+p\cdot q\) and \(p_0q_0-p\cdot q\).
As \(\operatorname{Tr}_{Ad}A=4(\operatorname{Re}A)^2-1\),
\[
 \mathcal G(P,Q)=p_0 q_0\langle B_P,B_Q\rangle,\qquad
 \mathcal G(P,Q)-\langle B_P,B_Q\rangle\in\mathcal I_{\ge4}.           \tag{2}
\]
For the second equality in chord order use
\(1-p_0=\|P-1\|^2/2\) in the quaternion norm and likewise
for \(Q\), so \(1-p_0q_0=(1-p_0)+p_0(1-q_0)\).
This identity works for inversion of faces and coincident
\(P=Q\), without dividing by a real part or by a Pfaffian.
The signs from true oriented stencils are retained in the
coefficients. Each \(\mathcal G\) is a real combination of actual
based closed words; the arbitrary choice of a different
contractible root transport can change the next cubic jet of a
quadratic comparison, not its leading quadratic jet. Equations
below use the stated actual transports.

## 2. Explicit local divergence match

R186's exact \(\Delta E=-2[Z,E]/3\) and R179's expansion
\(E=E_{\rm br}^{\rm ord}+E_3\) give an exact polynomial
representation of the physical row velocity
\[
 V_\Delta=\sum_\alpha c_\alpha[B_{P_\alpha},
                     [B_{Q_\alpha},B_{R_\alpha}]]+\mathcal I_{\ge4}.
                                                                        \tag{3}
\]
The enumeration is literal: substitute \(Z=a-c+d-f\) and the
two ordered bracket triples into \(-2[Z,E_{\rm br}^{\rm ord}]/3\);
extend the increasing triple by exterior sign; expand
\((1/4)L R_M d_2^*\) into its fixed transport paths (including
the chosen endpoint profile) and conjugate all three faces
of each term along each path. This gives the \(c_\alpha\) and
the actual three faces at the active-link root. It does not
drop the cubic part of the exact identity, and transports
are not replaced by their flat values in this list.

For the original left generator \(X_{e,a}\), differentiation of
a transport multiplying a face leaves that face's own chord.
Differentiation of a true plaquette occurrence replaces its
rooted \(B_P\) by \(n_e(P)T_a/4\) modulo a sum with at least
one actual chord. Here \(n_e(P)=0,1,-1\) is its incidence in the
stored oriented plaquette, not a count in its rebasing transport.
To see the asserted leading coefficient, move the insertion
generator to the starting point of the active edge. The
difference from \(T_a\) is an adjoint of a fixed **closed**
prefix transport minus \(T_a\); because the path is contractible,
the R181 ordered face-swap telescope writes it with at least
one actual face chord. The inverse link brings the minus sign
and the prefix through the negative hop. Consequently Haar
differentiation of the explicit remainder in (3) costs at most
one chord; it stays in \(\mathcal I_{\ge3}\). In the nested
term the leading derivative on the outside factor disappears
under \(\sum_a\langle T_a,\cdot\rangle\) by the self-contraction,
and \(\sum_a\langle T_a,[Z,[T_a,R]]\rangle=2\langle Z,R\rangle\).
Thus the exact finite local loop match is
\[
 M=\frac12\sum_\alpha c_\alpha
 \{n_e(Q_\alpha)\mathcal G(P_\alpha,R_\alpha)
     -n_e(R_\alpha)\mathcal G(P_\alpha,Q_\alpha)\},\qquad
 \operatorname{div}_{\rm Haar}Y_\Delta-M\in\mathcal I_{\ge3}.        \tag{4}
\]
The comparison uses the **original** invariant derivative basis.
Equation (2) changes a quadratic dot only at order at least
four. Thus (4)'s possible cubic mismatch is not from a
quadratic approximation to the two-face trace primitive.

## 3. Match each true motion contact at its own insertion

Take one actual fixed scalar reader \(F_i\), a real linear
combination of closed-adjoint traces (constants can be ignored).
If a traversal uses \(e\), cyclically rebase the trace at the
active-link root so the true derivative inserts the physical
\(s_o V_\Delta g\) there, where \(g\) is that rebased holonomy
and \(s_o=+1\) or \(-1\) according to the original oriented
occurrence. Repeated occurrences are counted individually.
For a negative hop the factor is \(\delta U^{-1}=-U^{-1}V_\Delta\)
before cyclic rebasing; it gives the stipulated sign, not a
reversed force. For quaternion \(g\), put \(B_g=(g-g^*)/8\).
The exact derivative of its adjoint trace at that occurrence is
\[
              -8s_o\,g_0\,\langle V_\Delta,B_g\rangle .            \tag{5}
\]
Use an ordered factorization of this specific nonwinding loop
into rebased elementary faces at the active root, by the same
adjacent-step telescope as R181. It gives
\(B_g=\sum_h B_{H_h}+\mathcal I_{\ge2}\), where \(H_h\)
are the actual oriented transported faces in that ordered
factorization, and \(g_0-1\in\mathcal I_{\ge2}\).
With the exact coefficients of (3), the prescription for
\(C_i^{\rm loop}\) is to sum over the reader words, all oriented
active occurrences, and each such \(H_h\), with reader
coefficient times
\[
 -8 s_o c_\alpha\big\{
  \mathcal G(P_\alpha,R_\alpha)\mathcal G(Q_\alpha,H_h)
 -\mathcal G(P_\alpha,Q_\alpha)\mathcal G(R_\alpha,H_h)\big\}.
                                                                        \tag{6}
\]
This uses the true orthonormal \(\mathrm{SU}(2)\) Lie identity
\(\langle[P,[Q,R]],H\rangle=
 \langle P,R\rangle\langle Q,H\rangle-
 \langle P,Q\rangle\langle R,H\rangle\).
Errors from \(V_\Delta\)'s fourth chord, the second chord in
\(B_g\)'s remainder, or a real quaternion factor in (5) cost
at least one beyond four. Equation (2) costs two beyond four
in the products. Hence \(Y_\Delta F_i-C_i^{\rm loop}\in
\mathcal I_{\ge5}\). If the word never uses \(e\), the list
in (6) is empty and the contact vanishes exactly; this includes
R186's coincident curl-reader witness. This construction
matches both original contact observations **separately**,
not a covariance after dropping either contact.

## 4. Why the matched signed remainder is little-o at the half-power

All differences above are exact sums of fixed point-roster
polynomials with transported chords. Scale as in R186,
and define
\(R_D=\beta^{3/2}(\operatorname{div}_{\rm Haar}Y_\Delta-M)\),
\(R_i=\beta^{5/2}(Y_\Delta F_i-C_i^{\rm loop})\).
In actual signed normalization the exact identity is
\[
 \sqrt\beta(X_\Delta-X_{\rm loop})
  =8\kappa_P(R_D,S_1,S_2)
   +8\kappa_P(\beta^{3/2}J_\Delta,S_1,S_2)
   +8\operatorname{Cov}_P(R_1,S_2)
   +8\operatorname{Cov}_P(S_1,R_2)
   +\beta^{-1/2}\kappa_P(\beta^3T_\Delta,S_1,S_2).                  \tag{7}
\]
Use R186's exact Haar identity before any matches; hence
the \(8/\beta\) motion coefficients and the sign of the
gauge-weight correction are not changed. Both real means in
each covariance are true. In #528's comparator \(S_i\) has
even quadratic leading part. \(R_D,R_i\) have homogeneous odd
gauge degree \(3,5\) respectively; terms of higher degree
carry explicit negative half-powers. With unscaled links
set to identity the leading \(\beta^{3/2}J_\Delta\) is cubic
in the gauge curl times an ordered fixed Fock bilinear.
The free gauge curl and Fock contractions are independent.
Under simultaneous sign reversal of the centered Gaussian
curl all four non-suppressed terms in (7) have zero free
value, including their centering terms. Scaled \(\beta^3
T_\Delta\) has bounded fixed-word moments. Uniform #528
finite-roster comparison now proves (1). If the marked words
fall in one or two co-moving bounded time strips, use the
corresponding one- or two-strip variant of that theorem.
No quantitative error for the leading odd comparison, no
growing time widths or arbitrary three independent inserts
are assumed. Even for the explicit R186 nonzero coefficient
this is matching, not discarding it.

[patch]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c/n1/research/joint65_20261211/wilson_patch_limit_dec12.md

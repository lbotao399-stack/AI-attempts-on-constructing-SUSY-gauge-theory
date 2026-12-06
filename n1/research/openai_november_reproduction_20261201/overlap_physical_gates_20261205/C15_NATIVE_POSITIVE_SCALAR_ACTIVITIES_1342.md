# Exact positive charge-pair activity expansion of native mixed-Weyl scalar pressure

Use the actual orthonormal real two-Weyl retained frame, including both charge partners of each real site-color row, on one original gauge history. Put \(u_i=\tau_i/(1+\tau_i)\) for the auxiliary terminal strengths, initially \(0\le u_i<1\); the actual single-noise strength is \(u_i=(bs_b)^{-1}\). Write \(J\) for the paired charge matrix in this frame, \(U\) for the diagonal matrix repeating each \(u_i\) on the two partners, and \(B_m=PD_m^{-1}P\) for \(D_m=m+(1-m)D\), temporarily \(0<m<1\). The normalized positive terminal scalar (using each pair's own reference scalar) is
\[
 F_m(\mathbf u)
 =p_m\frac{\mathrm{Pf}\,[J(I+U^{1/2}(B_m-I)U^{1/2})]}{\mathrm{Pf}(J)},
 \qquad p_m=\mathrm{Pf}(CD_m)>0 .
\]
Factor \(I+\tau_i\) per pair in the determinant lemma to get this formula, using the positive branch. The reference skew form is a direct sum of pair blocks. In its Pfaffian exterior expansion a factor from the reference form consumes *both* partners; all remaining labels each carry \(u_i^{1/2}\), so selecting a given pair completely in the variable part contributes exactly \(u_i\). Thus \(F_m=\sum_I a_I(m)\prod_{i\in I}u_i\) is multiaffine, with \(a_\varnothing(m)=p_m\).

## Coefficientwise positivity and chirality selection, even through zeros

In contrast to a general accretive matrix, this overlap compression also obeys \(\Re(B_m-I)\succeq0\). On an overlap eigenvalue \(\lambda\), \(s=|\lambda|\) and \(\Re\lambda=s^2\), so
\[
 \Re[(m+(1-m)\lambda)^{-1}]-1
 = \frac{m(1-m)(1-s^2)}{m^2+(1-m^2)s^2}\ \ge 0 .
\]
Compression preserves it and \(\gamma_5\)-Hermiticity. For a subset \(I\) set \(u_i=t\) on \(I\) and zero outside. Although \(t>1\) is not a physical terminal map, the displayed algebraic Pf polynomial is positive for all \(t\ge0\): \(I+t(B_m-I)|_I\) is accretive with real determinant and never singular, and its Pf orientation is fixed at \(t=0\). Its possible highest-degree coefficient is precisely \(a_I(m)\); if that coefficient were negative, the polynomial would eventually turn negative. Hence every \(a_I(m)\ge0\).

The physical raw polynomial coefficients have limits at \(m=0\): evaluate at the two fixed activities \(0\) and any \(u_*\in(0,1)\) per pair, where the original Pfaffian is a finite polynomial in \(D_m,\tau\) and its reference scalar is fixed; solve by multiaffine inversion. This gives \(a_I\ge0\) at every gauge field and \(a_\varnothing=p_0\), without division by the zero-field Pfaffian. The monomial on \(I\) is the Pfaffian of the contact-subtracted skew compression on those pairs multiplied by \(p_m\), with the pair orientation above.

More precisely let \(h_\pm\) be the fine chiral zero dimensions, \(h=h_++h_-\). On fixed \(U\),
\[
 B_m-I=m^{-1}P\Pi_0P-P\Pi_0P+K+O_U(m),\quad
 K=P[D^+-(I-\Pi_0)]P .
\]
The projector term is charge-preserving and chirally diagonal; its skew two-form has rank at most \(h\), and its \(h/2\)-th wedge already saturates precisely the projected radical. Any term with fewer than \(h/2\) poles dies against \(p_m\sim |p_\perp|m^{h/2}\). Terms with \(h/2\) poles and a remaining factor of the same projected radical form vanish identically by the exterior algebra. Therefore the remaining slots pair exclusively through the chirally off-diagonal \(K\). If a monomial uses \(\ell_\pm\) complete pairs of each chirality, its nonzero coefficients require
\[
 2\ell_\pm\ge h_\pm,\qquad
 \ell_+-\ell_-=(h_+-h_-)/2.
\]
If the projected radical loses rank in a selected subset, its coefficient vanishes. At a regular field \(h=0\), coefficients use equally many plus and minus pairs; for a chosen \((I_+,I_-)\) of equal sizes the coefficient divided by \(p_0\) equals \(|\det M_{I_+,I_-}|\) for the full complex cross-chirality inverse submatrix. One sees this by setting all selected activities to \(t\) and taking the leading power of \(\det(I+t^2M^*M)^{1/2}\); incomplete rank gives zero. This Pfaffian submatrix inequality is not a statement of physical reflected positivity.

## Exact thinning of both Weyl sides

Take frame pools of \(p_+,p_-\) pairs and independently choose uniform fixed-size subsets of \(q_+,q_-\) complete pairs. On a fixed actual gauge history with fixed activities on their surviving pairs, the average of any monomial of bidegree \((\ell_+,\ell_-)\) is multiplied by
\[
 \frac{\binom{q_+}{\ell_+}}{\binom{p_+}{\ell_+}}\,
 \frac{\binom{q_-}{\ell_-}}{\binom{p_-}{\ell_-}}.
\]
An empty chirality uses the degree-zero convention; infeasible positive degree is zero. This is simply the inclusion probability for its whole pairs. All terms have nonnegative coefficients. A regular nonconstant contribution shrinks by at least the product of the two thinning fractions; singular contributions with \(h\ge4\) shrink by at least the square of the larger fraction. The stronger exact multiplier retains the chiral index and the contact-free mixed degree. For independent Bernoulli thinning with probabilities \(t_i\) the fixed-field averaged polynomial is **exactly** \(F_0(\{t_i u_i\})\), valid through zeros. At fixed physical frame and original gauge fiber, all identities carry under the original pre-Pf gauge average with unchanged denominator \(Z_0\). This is a pressure comparison over auxiliary observables, not a change to the physical blocked law or an upper bound on the whole unsubsampled frame. No reviewed score is claimed.

Replay: 9,472 exact comparisons of the raw terminal Pfaffian with the multiaffine activity expansion and Bernoulli thinning, including 2,723 forbidden coefficient checks and 784 nonzero allowed coefficients. Modulo 1009 checks do not test real coefficient signs; these follow from accretivity and the orientation argument.

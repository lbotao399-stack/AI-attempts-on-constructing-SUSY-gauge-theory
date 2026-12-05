# B08.5: actual site-fraction and hard-band removal for the physical terminal right exit

December 5, 2026. Use the original AP adjoint overlap \(D\), actual canonical rooted terminal average \(Q=Q_b\), \(QQ^\dagger=I\), \(P=Q^\dagger Q\), and actual terminal \(b\asymp N\). The source \(\nu\) is the original coarse Ward row on this history. Let \(S=(D+\alpha P)^{-1}\), \(T=(D+\alpha P+\eta E)^{-1}\), \(\alpha,\eta\asymp b^{-1}\), with \(E\) the original positive orthogonal stabilization detector. Its actual stable right exit is \(v=ETQ^\dagger\nu\), and its exact compressed right reentry is
\[
 d_\nu=\alpha\eta QSv.
\]
An overall bounded canonical scalar \(c_b^{-1}\) does not affect the smallness. All inverse expressions use the regular original pivot, and the volume and spectral localization below are on the same history and the same \(b\). No alternate Ward clock or source is used.

## A sharp contact contraction without an inverse of \(D\)

Put \(C=\alpha QSQ^\dagger\). The original GW normalization is \(D+D^\dagger=2D^\dagger D\). Since \(\operatorname{Re}(D+\alpha P)=D^\dagger D+\alpha P\),
\[
 \operatorname{Re} C=\alpha\,Q S^\dagger(D^\dagger D+\alpha P) S Q^\dagger
 \succeq C^\dagger C .
\]
In particular both \(C\) and \(I-C\) are contractions: for \(I-C\) expand its square and use the displayed inequality. The original resolvent equation gives
\[
 QSD=(I-C)Q,\qquad QSD^\dagger=(I-C)Q(2D^\dagger-I),
 \qquad \|QSD\|,\|QSD^\dagger\|\le1.
\]
The latter uses the exact GW identity \(D^\dagger=D(2D^\dagger-I)\) and unitarity of \(2D^\dagger-I\). This is sharper than bounding \(D^\dagger\) through only the dissipative square, which costs \(\alpha^{-1/2}\). There is no requirement that \(D\) itself be invertible. For \(D_m=(1-m)D+mI\) with \(0<m<1\), the same result holds with \(D_m\) throughout: accretivity still gives \(\operatorname{Re} C\succeq C^\dagger C\), and normality gives \(D_m^\dagger=D_m U_m\) for a unitary \(U_m\) (also possible by any extension on the kernel). No such assertion is made for negative \(m\).

Write \(L=\mathbf 1_{[0,\xi)}(|D|)\), \(H=I-L\). On \(H\) the partial inverse of \(D\) has norm at most \(1/\xi\). Thus
\[
 \|QS H\|\le\xi^{-1},\qquad
 \|\alpha QS LQ^\dagger\|\le1+\alpha/\xi .
\]
The second inequality follows by subtracting the hard compression from \(C\), not by assuming the low subspace is captured by \(Q\). In particular the sharp cutoff may be \(\xi=f(b)/b\) for any \(f(b)\to\infty\) with \(f(b)=o(b)\). This puts all singular values above a slowly enlarged physical ultrasoft window into an explicit small term, on every original rough history.

## Site geometry removes the original retained portion of the low exit

Suppose \(E\) is supported on its actual sites \(\mathcal E\), meaning \(E=1_\mathcal E E1_\mathcal E\). Set \(s_{\max}=\max_B|\mathcal E\cap B|/b^4\) using the true disjoint \(b^4\)-site cells. Each literal rooted row of \(Q\) is the uniform \(b^{-2}\) sum of unitary spin/color parallel transports in its cell (with original AP signs, if present), so Cauchy--Schwarz, separately in each cell, gives \(\|QE\|\le\|Q1_\mathcal E\|\le\sqrt{s_{\max}}\). This uses no shape approximation, independence, flatness, and no eigenfunction delocalization. If the terminal side \(M=N/b\) is fixed, \(s_{\max}\le M^4|\mathcal E|/N^4\).

With \(x=TQ^\dagger\nu\), test the stabilized equation with \(x\). It yields \(\alpha\|Qx\|^2+\eta\|Ex\|^2\le\|Qx\|\|\nu\|\), hence \(\eta\|v\|\le\tfrac12\sqrt{\eta/\alpha}\|\nu\|\). Split the *actual* exit as
\[
 v=Hv+LQ^\dagger Qv+r,\qquad r=L(I-P)v .
\]
Then deterministically
\[
 \frac{\|d_\nu\|}{\|\nu\|}
 \le C_0\,\frac{\alpha}{\xi}
     +C_0(1+\alpha/\xi)\sqrt{s_{\max}}
     + \frac{\alpha\eta\|QS r\|}{\|\nu\|}.
\]
In particular the small-site factor pays for the retained low part even when it is delivered across an exact \(D\)-zero mode. The unretained right residual is genuinely *both* site-marked (before the restriction) and in the ultrasoft band; it is not the whole unretained inverse source arm, which already fails to be small on actual flat holonomies. Without any site assumption, the same proof uses \(\eta\|Qv\|/\|\nu\|\) instead of \(\sqrt{s_{\max}}\). Another allowed choice is a true same-field coarse vector \(y\), using \(r=Lv-LQ^\dagger y\) and \(\eta\|y\|/\|\nu\|\); this may isolate a more localized least-squares residual without changing the original action.

## One genuine conditional source cofactor remains

At each regular original pivot, \( \alpha\|QS r\|^2\le\operatorname{Re}\langle r,Sr\rangle\), with the exact identity
\[
 \alpha\eta^2 \operatorname{Re}\langle r,Sr\rangle
 =\|\alpha\eta QS r\|^2+
   \alpha\eta^2\|r-\alpha P S r\|^2 .
\]
Use the nonnegative four-element symmetry-orbit average of \(|r\rangle\langle r|\), namely the average over \(1,\Gamma,\mathcal J,\Gamma\mathcal J\), divided by \(C_1 b^2\|\nu\|^2\), with \(C_1\) fixed. It is rank at most four, chiral/charge compatible, norm at most one by stabilized energy, and supported in \(L\), since \(|D|\) commutes with \(\Gamma,\mathcal J\). The projector \(I-P\) need not commute with \(L\). Keep the stated order. This actual detector can be set to zero where the original body is zero and for \(\nu=0\), since the target here is the original positive body average over regular pivot fields. Then the first true Pf derivative divided by the original body normalization on the actual coarse fiber is
\[
 h_\xi=
 \frac{\int W\, p_A\,\operatorname{Re}\langle r,Sr\rangle}
      {2 C_1 b^2\|\nu\|^2\int W\,p_A}.
\]
Here \(p_A\) is the original positively oriented Pfaffian on this history. This is also the bounded first coefficient of the actual auxiliary detector insertion polynomial; only the single derivative is used and no division takes place on zero-body fibers. If a raw nonzero insert across zero-body sectors is needed for a different observable, this bound does not represent it. For fixed coarse \(U_b,\nu\), the original conditional probability therefore satisfies
\[
 \frac{\left(\mathbb E_A\|d_\nu\|^2\right)^{1/2}}{\|\nu\|}
 \ \le\ C_2\!\left[
 \frac{1}{b\xi}+
 \left(1+\frac{1}{b\xi}\right)(\mathbb E_A s_{\max})^{1/2}
 +\sqrt{h_\xi/b}\right].
\]
This is a cutoff-uniform deterministic localization step and a stricter unresolved same-law target than controlling the full-band unretained cofactor. It makes no estimate of actual \(s_{\max}\) for an unspecified detector or of the remaining \(h_\xi\), does not transfer a positive-mass result to the massless law, and does not prove B08.5 or a score change.


**Scope for the previously chosen guard.** The earlier stabilized-pivot theorem used a union of whole \(b\)-cells (and their whole-cell guard), for which \(s_{\max}=1\) whenever the union is nonempty. The small-site fraction estimate is therefore not a gain for that particular guard at physical scale by itself. The hard-band reduction applies unconditionally on its regular source histories, while its retained term is the exact \(\eta\|Qv\|/\|\nu\|\) and still needs an actual estimate. Choosing a finer sparse stabilization for which the site gain applies would separately require proving its true stable pivot gap; no such choice is inserted into the actual calculation here.

The accompanying algebraic replay gives 89,790 exact finite-field contact and reentry assertions, including 238 invertible-pivot examples with exactly singular fine \(D\). These fixtures check the algebra, not the geometric prevalence or any physical gate.


If \(b\xi\) is bounded below, the true compressed correction \(\|d_\nu\|\le2\|\nu\|\) (both stabilized and unstabilized contacts contract), and the hard and retained upper bounds are at most \(C\|\nu\|\). Consequently the residual itself obeys \(\|\alpha\eta QS r\|\le C\|\nu\|\) on all regular histories. In the exact identity for its positive energy the second term is then \(O(\alpha)\|\nu\|^2\), because \(\eta\|r\|\le C\|\nu\|\) as well. Thus \(h_\xi=O(b)\) pointwise after its density factor is removed and on every original conditional fiber with positive normalizer. When hard and retained terms really vanish, the condition \(h_\xi=o(b)\) is equivalent to the original normalized squared right reentry tending to zero; it is not simply a stronger sufficient norm unrelated to the signed action. The boundedness does not improve to \(o(b)\) by this argument.

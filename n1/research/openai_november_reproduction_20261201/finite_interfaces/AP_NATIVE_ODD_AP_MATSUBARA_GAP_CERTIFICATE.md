# Native AP odd susceptibility: separate the contact and test an \(N^{-1}\) gap band

## The exact native transfer statement

Take the positive one-step transfer \(T\) already used in the finite-cutoff physical, Gauss-projected AP trace, and retain the physical normalization \(Z=\operatorname{Tr}T^N\). Use actual time-slice Hermitian gauge-dressed odd insertions \(A_i\), so matrix elements connect opposite fermion parities. For real source vectors use the symmetric row
\[
 C_{ij}(n)=\frac{\operatorname{Tr}(T^{N-n}A_iT^nA_j+T^{N-n}A_jT^nA_i)}{2Z},
 \qquad 0\le n<N.
\]
The source times are the original fine clock. The proof applies whenever the displayed traces and corresponding doubly summed endpoint mass are finite, in particular for bounded slice insertions in the finite-cutoff transfer setting. It requires no spectral gap lower bound or \(T^{-1}\).

Define \(C(n+N)=-C(n)\), and write \(z=e^{i\omega}\), \(z^N=-1\), \(0<\omega<\pi\). Then for the original sum \(F(z)=\sum_{n=0}^{N-1}z^n C(n)\),
\[
   \operatorname{Re}F(z)=\tfrac12M_0,\qquad
   \operatorname{Im}F(z)=\tfrac{\sin\omega}{2}\int_{[0,\infty]} \frac{dM(x)}{x+1-\cos\omega}.
\]
Here \(M\) is a positive matrix-valued measure, \(M_0=M([0,\infty])\), and the expression for the real part is just \(M_0/2\), including the entire mass at infinity. Explicitly,
\[
  M_{ij}(B)=Z^{-1}\sum_{a,b}(t_a^N+t_b^N)\operatorname{Re}
     [ (A_i)_{ab}\overline{(A_j)_{ab}}]\,
     {\bf 1}_{x_{ab}\in B},\quad
  x_{ab}=\frac{(t_a-t_b)^2}{2t_at_b},
\]
where \(t_a>0,t_b=0\) or vice versa gives infinity; double zero pairs contribute nothing. In particular \(M_0=\langle\{A_i,A_j\}\rangle_{\rm AP}\). This is the actual same-slice contact; neither divide it away nor assert it is small. If the specified action/source calculus has additional seagulls independent of this transfer product, strip those separately using the original coincident-source rule before applying the identity.

Proof: for \(r=t_b/t_a>0\) the contribution from one ordered pair to the geometric sum is \((t_a^N+t_b^N)/(1-zr)\), since \(z^N=-1\). Average the ordered pair with its reverse (the real row tensor is unchanged). For \(c=(r+r^{-1})/2\), the average kernel is
\[
  \frac12\left(\frac1{1-zr}+\frac1{1-z/r}\right)
  =\frac{1-zc}{1-2zc+z^2}
  =\frac12+\frac{i\sin\omega}{2(c-\cos\omega)} .
\]
For one eigenvalue zero, only the term with positive left endpoint contributes at \(n=0\); this gives exactly the same limiting \(1/2\) kernel after ordered-pair averaging. Absolute convergence follows by \(t_a^{N-n}t_b^n\le(1-n/N)t_a^N+(n/N)t_b^N\) and entrywise Cauchy–Schwarz. This keeps both thermal orientations and their genuine vacuum. Equivalently \(C(n)=C(N-n)\) at separated times, and each such AP pair contributes purely imaginary at fermionic frequencies. The real part provides an exact contact diagnostic even when \(T\) has null space.

## Two positive frequencies certify a genuine low-gap mass

Write \(y=1-\cos\omega\), and directly compute the Hermitian row susceptibility
\[
 K(y)=\frac{2y}{\sin\omega}\,\operatorname{Im}F(e^{i\omega})
     =\int\frac{y}{x+y}\,dM(x).
\]
For \(0<y_1<y_2\), choose \(a>0\), put \(\kappa=y_1(a+y_2)/(y_2(a+y_1))\), and define
\[
 L(a)=\frac{K(y_1)-\kappa K(y_2)}{1-\kappa}.
\]
Then \(M([0,a])\succeq L(a)\) and also
\[
 \int_{[0,a]}\frac{y_2}{x+y_2}\,dM(x)\succeq L(a).
\]
Indeed the scalar ratio \((y_1/(x+y_1))/(y_2/(x+y_2))\) decreases from \(1\) to \(y_1/y_2\) and equals \(\kappa\) at \(a\). Divide its excess by \(1-\kappa\) and multiply by \(y_2/(x+y_2)\); it is at most the cutoff-weighted latter kernel everywhere. Thus even if \(M_0\) is dominated by null-transfer modes or UV contacts, it is not a necessary denominator in this certificate. If \(K(y_2)\) is nonsingular and \(K(y_1)\succeq(\kappa+\epsilon(1-\kappa))K(y_2)\), then at least an \(\epsilon\) Loewner fraction of the original low-frequency weight is carried by the band. Use the actual native \(K(y_2)\), not a bare or flattened source proxy. A stronger usable variant subtracts calibrated upper bounds on each input error in Loewner order: if measured matrices have \(-E_j\preceq\widetilde K(y_j)-K(y_j)\preceq E_j\), the right hand side becomes \((\widetilde K_1-\kappa\widetilde K_2-E_1-\kappa E_2)/(1-\kappa)\). This includes sign-sensitive absolute errors, not test counts.

At the smallest two positive AP frequencies \(\omega_j=(2j-1)\pi/N\), \(a=\cosh(\Lambda/N)-1\) tests \(|\log(t_a/t_b)|\le\Lambda/N\) and \(\kappa\to(\Lambda^2+9\pi^2)/(9(\Lambda^2+\pi^2))\). For fixed positive \(\Lambda\), the inequality is not asymptotically ill-conditioned merely from taking the original clock. If a nonzero lower resolution is also needed, use a third positive \(y_0<y_1<y_2\) and
\[
  w(x)=\frac{y_2}{x+y_2}\,
  \frac{(x-b)(a-x)}{(x+y_0)(x+y_1)} .
\]
Scaling by \(c=y_0y_1/(a-b)^2\) makes \(cw\le y_2/(x+y_2)\) on \([b,a]\) and nonpositive outside. Partial fractions use only the three original \(K(y_j)\); this tests an annulus excluding exact zero gaps. Explicit coefficients are \(c\, y_2(-y_j-b)(a+y_j)/[y_j\prod_{k\ne j}(y_k-y_j)]\). Both window tests are sufficient, not necessary.

The exact replay checks the ordered-pair identity with rational fermionic roots in a quadratic field, the null-transfer contact, PSD contraction on mixed finite matrix fixtures, both scalar filters and the partial fractions. These are algebraic tests. A genuine \(X_4\) advance still needs to evaluate or bound the two or three native susceptibilities along the same interacting tuned history and to compare \(K(y_2)\) at the original renormalization scale. Equal-time positivity, a free spectrum, a fixed-field Gram, or one exact finite moment alone cannot supply that input.

## Transfer back to a separated physical clock

For \(0<t<N\), regroup the same ordered-pair sum at the original time:
\[
 C(t)=\int_{[0,\infty]} g_{N,t}(x)\,dM(x),\qquad
 g_{N,t}(\cosh\Delta-1)=
 \frac{\cosh((N/2-t)\Delta)}{2\cosh(N\Delta/2)},\quad g_{N,t}(\infty)=0.
\]
The formula holds for the same row tensor and source ensemble, with no coincident insertion. The scalar ratio decreases with \(|\Delta|\): the derivative of its logarithm for \(\Delta>0\) is \(u\tanh(u\Delta)-v\tanh(v\Delta)\le0\) with \(u=|N/2-t|<v=N/2\). In the target band set \(\Delta=\Lambda/N\). Thus
\[
 C(t)\succeq
 \frac{\cosh((1/2-t/N)\Lambda)}{2\cosh(\Lambda/2)}\,M([0,a])
 \succeq
 \frac{\cosh((1/2-t/N)\Lambda)}{2\cosh(\Lambda/2)}\,L(a).
\]
The same conclusion holds using the annulus certificate. At \(t=N/3\) this factor is \(\cosh(\Lambda/6)/(2\cosh(\Lambda/2))\), independent of cutoff. Consequently a positive two-frequency margin really would produce a relative bound at the separated original clock in the physical odd Gram, not merely a nonzero Matsubara statistic. It still requires a lower comparison of \(K(y_2)\) on the renormalized source subspace, and does not produce a graded continuum reconstruction alone.

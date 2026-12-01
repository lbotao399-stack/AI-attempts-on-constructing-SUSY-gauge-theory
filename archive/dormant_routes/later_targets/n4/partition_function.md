# The periodic partition function of the scalar-charge regulator vanishes

**Theorem.** For Claude's deformed twisted $U(N)$ lattice action, take finite periodic volume $V$, positive deformation $\kappa$ and positive lattice coupling $\lambda$. Integrate the auxiliary field by its Gaussian prescription and use periodic fermions. The unnormalized integral of every parameter-independent polynomial annihilated by the scalar supercharge $\mathcal Q$ is zero. In particular the periodic partition function is zero for every $N$ and $V$. [Regulator and scalar Ward identity](exact_q_regulator.md)

## Constant auxiliary shift

Let $\eta(n)$ be the site fermion and $d(n)=\mathcal Q\eta(n)$ its auxiliary field. Add $h$ times the site sum of $\operatorname{Tr}\eta(n)$ to the gauge fermion, with $h\in\mathbb R$. Its contribution to the action $S(h)$ is

$$
S(h)-S(0)=\frac{Nh}{2\lambda}
 \sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}d(n).
$$

The Hermitian matrix $X_n$ in the auxiliary field equation shifts to $X_n+h\mathbf1_N$. The fermion matrix is independent of $h$. In the original regulator $\|\mathcal U\|^2$ is the sum of squared Hilbert–Schmidt norms of the five complex links per site. Periodicity telescopes the trace of the backward covariant difference, so

$$
\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}(X_n+h\mathbf1_N)
=\kappa\|\mathcal U\|^2+(h-5\kappa)NV .
$$

At fixed links, shift the auxiliary contour to $d(n)=X_n+h\mathbf1_N+\mathrm iY_n$, where $Y_n$ is Hermitian. The auxiliary integral is an entire Gaussian times a polynomial for each Berezin coefficient. The positive bosonic action after this integration is $S_B(h)$. Dropping the curvature norm and applying the Hilbert–Schmidt inequality to the site matrices against their common identity gives

$$
S_B(h)\ \ge\ \frac{[\kappa\|\mathcal U\|^2+(h-5\kappa)NV]^2}{4\lambda V}.
$$

On any compact real $h$-interval this controls polynomial insertions and their derivatives by an integrable function. For example $(x+b)^2\ge x^2/2-b^2$ with $x=\kappa\|\mathcal U\|^2$. Integrating a fermionic monomial gives the Pfaffian of the matrix on its complementary generators, with the sign of the Berezin ordering. These coefficients are polynomially bounded even at zeros of the full Pfaffian. Together with the auxiliary Gaussian this proves absolute convergence after Berezin integration.

## Differentiation on the shifted contour

Let $I_\Omega(h)$ denote the unnormalized integral of a polynomial insertion $\Omega$ in the original fields, with no explicit $h$. After shifting $d$ and expanding the Grassmann integrand, differentiation of $\Omega$ through $d$ is $-\mathrm i$ times differentiation in the simultaneous identity direction $Y_n\mapsto Y_n+s\mathbf1_N$. Integrate this derivative by parts against the Gaussian with exponent $-N\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}Y_n^2/(4\lambda)$. Its contribution to $I_\Omega'(h)$ inserts $-\mathrm iN\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}Y_n/(2\lambda)$. Differentiation of $S_B(h)$ supplies $-N\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}(X_n+h\mathbf1_N)/(2\lambda)$. Together these yield the insertion of the original $d(n)$,

$$
I_\Omega'(h)=-\frac{N}{2\lambda}
 \int \Omega\left(\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}d(n)\right)e^{-S(h)} .
$$

All integrals use the same ordered Berezin and bosonic measures as at $h=0$. In shifted coordinates $\mathcal QY_n=\mathrm i\,\mathcal QX_n$. The shift is constant and the divergence of $\mathcal Q$ stays zero. The decay estimate justifies integration by parts in each real coordinate, including the real and imaginary parts of the link variables for the Wirtinger derivative. Since $\mathcal Q S(h)=0$, the integral of a $\mathcal Q$ derivative vanishes. For $\mathcal Q\Omega=0$, the integrand on the right is, up to the Grassmann parity sign of $\Omega$, the $\mathcal Q$ derivative of $\Omega\sum_{\substack{n\\\text{periodic sites}}}\operatorname{Tr}\eta(n)$ times $e^{-S(h)}$. Thus $I_\Omega'(h)=0$ at every finite real $h$. [Scalar charge and measure](exact_q_regulator.md)

For $h\ge5\kappa$ the cross term in the bosonic bound is nonnegative. For constants $C_\Omega$ and $m_\Omega$ independent of this $h$, Gaussian integration and the finite polynomial degree give

$$
S_B(h)\ge\frac{\kappa^2\|\mathcal U\|^4}{4\lambda V}
              +\frac{N^2V(h-5\kappa)^2}{4\lambda},\qquad
|I_\Omega(h)|\le C_\Omega(1+h)^{m_\Omega}
                 \exp\!\left[-\frac{N^2V(h-5\kappa)^2}{4\lambda}\right] .
$$

Constancy and the limit at $+\infty$ prove $I_\Omega(0)=0$. The unit insertion gives $Z(0)=0$. The compactness of the zero-action norm shell and the exact scalar quantum master equation of the deformed action are compatible with this cancellation.

## Cancellation at fixed link norm

After integrating the auxiliary field and fermions in the unit insertion, push the resulting finite complex measure forward by $x=\|\mathcal U\|^2$ to obtain a measure $\mu$ on $[0,\infty)$. Expanding the square in the action gives the exact relation

$$
Z(h)=\exp\!\left[-\frac{N^2Vh^2}{4\lambda}
                  +\frac{5\kappa N^2Vh}{2\lambda}\right]
       \int_0^\infty e^{-N\kappa h x/(2\lambda)}\,\mathrm d\mu(x).
$$

For $h=0,1,2,\ldots$ all these integrals vanish. The pushforward by $x\mapsto e^{-N\kappa x/(2\lambda)}$ therefore annihilates every polynomial on $[0,1]$. Uniform polynomial approximation and finite total variation give the zero measure. The map is one-to-one with a continuous inverse on $(0,1]$, hence $\mu=0$. Every bounded radial bosonic insertion consequently has zero unnormalized integral. The argument concerns this deformed periodic regulator at fixed volume. [Exact Gaussian-moment and finite-lattice checks](auxiliary_shift.py)

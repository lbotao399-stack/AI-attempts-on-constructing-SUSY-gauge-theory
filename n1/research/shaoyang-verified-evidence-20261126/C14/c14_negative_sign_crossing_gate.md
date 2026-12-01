# Signed C14: a necessary low-mode event for negative Pfaffian

**Scope.** Arbitrary compact adjoint SU(2) links on the original finite thermal Wilson lattice, including nonflat fields and antiperiodic fermion time. Set $m=-\delta<0$ in the physical bare window. The sign is calibrated by the original oriented Pfaffian at large positive $m$. This is a pointwise support condition for the negative sector, not a probability bound.

## Real Wilson crossings and the harmless zero at mass zero

In the [pinned Wilson stencil and thermal shift convention, W2 at 72cd7b4a](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md), write
$$
 D_W(m)=mI+K+A,\qquad
 K=\sum_{\mu=1}^4\left[I-\tfrac12(T_\mu+T_\mu^*)\right]\succeq0,\qquad A^*=-A .
$$
Here $T_\mu$ is the unitary spin-independent adjoint transport shift, including the fixed antiperiodic thermal seam sign; it need not commute with the other shifts. Each term contributes $\frac12\|(I-T_\mu)\psi\|^2$ to the quadratic form. The corresponding covariant Laplacian uses the convention $\Delta=2K$.

Let $S$ be the common fixed space of the four shifts on site-color vectors. Then $\ker K=S\otimes\mathbb C^4$. That space and its orthogonal complement reduce each $T_\mu$, $K$, and $A$, and $K=A=0$ on the fixed space. The mass-zero Wilson operator has no additional zero on the orthogonal complement, since any zero there would force $\langle\psi,K\psi\rangle=0$ and then $\psi=0$. Thus $\det D_W(m)$ has a mass-zero root of exact order $4\dim S$, and the oriented real Pfaffian has a root of order $2\dim S$. Its sign cannot flip at zero, including if a compact holonomy cancels the thermal sign. This argument does not presume a uniformly positive gap on the complement.

For positive $m$, accretivity of $D_W(m)$ excludes zeros; the positive calibration therefore applies all the way down to zero from above. For $P(-\delta)<0$, where $P(m)$ is the oriented Pfaffian, there must be a real root $m_*=-\delta_*$ with $0<\delta_*<\delta$ of odd Pfaffian multiplicity, because the mass-zero root is even and $P(-\delta)\ne0$. Equivalently the number of odd roots in the open interval, counted by parity, must be odd. This is an algebraic sign-changing crossing, not an assertion of a differentiable transverse eigenvalue branch. Since $\det D_W$ is the Pfaffian square up to a fixed nonzero convention factor, the crossing has $D_W(m_*)\psi=0$ for nonzero $\psi$. The vector has no fixed-space component (the mass on that space is nonzero), and
$$
 \frac{\langle\psi,K\psi\rangle}{\|\psi\|^2}=\delta_*.
$$
Writing $\lambda^{\rm red}_1(\Delta)$ for the bottom on the orthogonal complement of exact parallel modes (use $+\infty$ for an empty complement), one obtains
$$
 P(-\delta)<0\quad\Longrightarrow\quad
 \lambda^{\rm red}_1(\Delta)<2\delta .
$$
In particular a certified reduced lower gap of $2\delta$ suffices for **nonnegative** Pfaffian. A strictly greater gap makes the endpoint invertible and the sign strictly positive. All tests use the original physical stencil, not the compressed W2 operator with added $Q^TQ$.

## What same-normalizer probability is missing

Let $\mu_{\rm abs}$ have density $e^{-S_W/g^2}|P(-\delta)|/Z_{\rm abs}$ against the original Haar product, and use the positive original physical thermal normalization $Z$ from the [pinned signed mass transfer note](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8a3955f7e378c1e7779e4e9123f4a83a8ce63e84/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L64-L114). Precisely,
$$
 \frac{Z_{\rm abs}}{Z}=\frac1{1-2\mu_{\rm abs}(P(-\delta)<0)} .
$$
An adequate next supplier is a uniform $\mu_{\rm abs}$ bound below $1/2$ with a positive margin for the **odd net-crossing event**. A stronger sufficient bound would be $\mu_{\rm abs}(\lambda^{\rm red}_1(\Delta)<2\delta)\le p<1/2$, giving $Z_{\rm abs}/Z\le (1-2p)^{-1}$. Neither a pure-gauge probability nor a signed unconditioned expectation of a bounded observable controls this absolute-Pfaffian-weighted event. No cutoff- or volume-uniform event bound is proved here.

The lowest-mode filter can be overly inclusive even in the original regulator. On identity links with antiperiodic temporal period $N_t=256$, the lowest eigenphase has spatial signs trivial and $p_4=\pi/256$, with no parallel zero. Then $\lambda_1(K)=1-\cos(\pi/256)\le \pi^2/(2\cdot256^2)<5/256^2<1/2592$. Thus the filter fires at $\delta=1/2592$ although the Pfaffian is positive by the exact flat symbol. This makes the odd-crossing target sharper than merely proving a covariant spectral tail.

Exact rational check of the final strict comparison:
~~~python
from fractions import Fraction as F
assert F(5, 256**2) < F(1, 2592)
print(F(5, 256**2), F(1, 2592))
~~~

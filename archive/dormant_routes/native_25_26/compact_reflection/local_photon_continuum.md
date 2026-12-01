# Reflection positivity for smoothly smeared curvatures in the ordered limit

Fix the periodic four-torus of physical side $\ell$, zero external flux and angles, the four-corner action, and its complete massless adjoint Majorana measure. First take $g\downarrow0$ on each fixed lattice, then $a=\ell/N\downarrow0$ with $6\mid N$. Let $f$ be a real smooth two-form supported strictly inside the positive time half, with zero spatial integral for every component at every time. The flat metric supplies its raised components $f^{\mu\nu}$ in the given orthonormal coordinate frame. The construction works jointly for every fixed finite family of such forms.

## Compact plaquettes and their Gaussian limit

Write $P_{\mu\nu}(x)$ for the skew part of the positive oriented plaquette based at the site $x$, and $C_x$ for the physical cube of side $a$ centered there. The Pauli-valued insertion is

$$
\frac1{ga^2}
\sum_{\substack{x\\\mathrm{lattice\ sites}}}
\sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
\left(\int_{C_x} f^{\mu\nu}(y)\,\mathrm d^4y\right)
T(x)P_{\mu\nu}(x)T(x)^{-1}.
$$

For all the insertions on one half use one root and transports $T(x)$ along that half. For small enough $a$, all their plaquettes lie strictly inside. Bounded continuous functions of the resulting vectors invariant under simultaneous adjoint conjugation give gauge-invariant compact observables. Paths may be chosen inside a common contractible spatial patch whenever the test supports admit one. The spatial sums of the cell weights vanish on every lattice time slice, exactly.

In a central weak-coupling chart the link logarithms are $\sqrt g X_\mu+gY_\mu(x)$, with constant $X$ and centered transverse mean-zero Gaussian $Y$ in the limit. On bounded rescaled-coordinate sets, $P_{\mu\nu}(x)/g$ converges to $[X_\mu,X_\nu]+(\mathrm dY)_{\mu\nu}(x)$, the latter the forward lattice curl. Every transport acts by the identity in the limit, including central seams. Paths have fixed length at fixed $N$. The weights cancel each constant commutator. The weak-coupling tightness and boundedness of the tested cylinder function give the joint Gaussian curl limit. Apply the same argument jointly to the reflected and unreflected families, using a root on each half. The invariance of each cylinder function removes its root gauge rotation. [Central charts and compact tails, §§1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee02bad01a3fa28f358ae58857c7c99c3b5/n1/weak_coupling_measure.md) · [Four-corner periodic law, §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee02bad01a3fa28f358ae58857c7c99c3b5/n1/twisted_small_volume.md)

## Fixed physical Fourier modes and ultraviolet summability

For a physical Fourier momentum $K=2\pi j/\ell$, $j$ in a centered set of $N^4$ integral representatives, define the cell transform $\widehat f_a(K)$ by summing each integrated cell weight times $e^{-\mathrm iK\cdot ax}$. Here $x$ is the integer site label. The Fourier covariance of two such insertions $f,h$ for one orthonormal Pauli color is

$$
\ell^{-4}\sum_{\substack{K\\\mathrm{lattice\ Fourier\ modes}}}
\big\langle\widehat f_a(K),\,
(\mathrm d H_g^+\mathrm d^\dagger)(aK)\widehat h_a(K)\big\rangle .
$$

The Hermitian pairing is the Euclidean two-form metric, summing each plane once. The pseudoinverse $H_g^+$ inverts the transverse gauge Hessian and vanishes on its kernel. The multiplier at zero is set to zero. Counting-normalized lattice plane waves contribute $N^{-4}$, while the two insertions contribute $a^{-4}$, giving precisely $\ell^{-4}$. The three Pauli colors have independent identical covariances. The operator $\mathrm d$ at momentum $k$ is exterior multiplication by the one-form with components $e^{\mathrm i k_\mu}-1$. Since $H_g\ge c\,\mathrm d^\dagger\mathrm d$ on the transverse space, the displayed curvature operator has norm at most $1/c$ uniformly. For fixed $K\ne0$ it tends to

$$
\frac{(\mathrm i K\wedge)(\mathrm i K\wedge)^\dagger}{|K|^2}.
$$

Indeed the gauge line converges to the $K$-line, $a^{-1}\mathrm d(aK)$ converges to $\mathrm iK\wedge$, and the transverse Hessian divided by $a^2$ tends to $|K|^2$ times the transverse identity by its unit Maxwell residue. [Free gauge Hessian, §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d8649ee02bad01a3fa28f358ae58857c7c99c3b5/n1/gauge_block.md)

For fixed $K$, the cell transform tends to the unnormalized continuum Fourier integral by continuity. For any positive integer $s$, discrete summation by parts through $s$ differences in direction $\mu$ bounds $|1-e^{\mathrm i aK_\mu}|^s|\widehat f_a(K)|$ by $a^s\|\partial_\mu^s f\|_{L^1}$. This follows by writing the $s$ differences of each cell integral as integrals of $s$ translated ordinary derivatives. Since $|1-e^{\mathrm i aK_\mu}|\ge 2a|K_\mu|/\pi$ in the chosen Fourier domain, using the largest component gives $|\widehat f_a(K)|\le C_{f,s}(1+|K|)^{-s}$. Choosing $s>4$ and extending by zero outside the Fourier domain proves convergence of the covariance sum by domination. Exact zero spatial mean removes every $\mathbf K=0$ mode; all temporal frequencies, including $K_0=0$ at $\mathbf K\ne0$, are retained.

On the linearized curls, time reflection takes a temporal plaquette to minus the positively oriented one translated by a single temporal step. Spatial plaquettes keep their orientation. This follows by reversing the one temporal edge direction in the elementary curl. Link reflection $t\mapsto a-t$ adds a further one-site shift relative to site reflection $t\mapsto-t$. Each shift contributes a unit Fourier phase tending to one at fixed physical momentum. The bounded multiplier and the cell-transform decay above also dominate every reflected sum. The limiting reflection of a two-form has one minus sign for each temporal slot. Thus the entire finite real Gaussian vector, including its reflected half, converges in distribution.

## Periodic Maxwell reflection form

For the continuum curl smeared with $f$, integration by parts couples the Gaussian vector potential to the conserved current $J^\nu=-\partial_\mu f^{\mu\nu}$. The Euclidean metric identifies vector and covector in this pairing. The factor $1/2$ in the full antisymmetric tensor contraction cancels the two terms in the curl. Commutativity of derivatives gives $\partial_\nu J^\nu=0$, and $J$ is supported strictly inside the positive time half. The limiting covariance per color is the scalar Green operator $(-\partial^2)^{-1}$ on each current component, since its longitudinal gauge term pairs to zero. Reflection changes the sign of $J^0$.

Fix spatial Fourier momentum $\mathbf p\ne0$ and write $\omega=|\mathbf p|$. Use the unnormalized spatial transform $J(t,\mathbf p)=\int e^{-\mathrm i\mathbf p\cdot\mathbf x}J(t,\mathbf x)\,\mathrm d^3x$. On the time circle the scalar Green function at $0<u<\ell$ is

$$
\frac1\ell\sum_{\substack{K_0\in(2\pi/\ell)\mathbb Z\\\mathrm{temporal\ modes}}}
\frac{e^{\mathrm iK_0u}}{K_0^2+\omega^2}
=\frac{e^{-\omega u}+e^{-\omega(\ell-u)}}{2\omega(1-e^{-\omega\ell})}.
$$

Periodize $e^{-\omega|u|}/(2\omega)$ to obtain the right side and its Fourier coefficients. The reflected argument is $u=t+s$ with $0<t,s<\ell/2$. Write $I_-=\int_0^{\ell/2}e^{-\omega t}J(t,\mathbf p)\,\mathrm dt$ and $I_+=\int_0^{\ell/2}e^{\omega t}J(t,\mathbf p)\,\mathrm dt$. The longitudinal spatial part of each cancels its negative time part. Indeed, integration by parts in $\partial_t J^0+\mathrm i\mathbf p\cdot\mathbf J=0$ gives

$$
\mathbf p\cdot\mathbf I_-=\mathrm i\omega I_-^0,\qquad
\mathbf p\cdot\mathbf I_+=-\mathrm i\omega I_+^0.
$$

Hence the reflected form for any complex linear combination of the real smearings equals, for one Pauli color,

$$
\frac1{\ell^3}
\sum_{\substack{\mathbf p\in(2\pi/\ell)\mathbb Z^3,\ \mathbf p\ne0\\\mathrm{spatial\ Fourier\ modes}}}
\frac{
\left|\mathbf I_--\mathbf p(\mathbf p\cdot\mathbf I_-)/\omega^2\right|^2
+ e^{-\omega\ell}
\left|\mathbf I_+-\mathbf p(\mathbf p\cdot\mathbf I_+)/\omega^2\right|^2}
{2\omega(1-e^{-\omega\ell})}\ \ge0 .
$$

Both transverse polarizations and the backward time-circle term are retained. For example take $f^{23}=b(t)\cos(2\pi x_2/\ell)$ with its antisymmetric partner and all other components zero, where $b$ is a nonzero nonnegative smooth test supported in the positive time half. Its third current component has a nonzero transverse spatial Fourier coefficient at $\mathbf p=(0,2\pi/\ell,0)$, so the displayed form is strictly positive.

## Bounded invariant cylinders

For the finite Gaussian vector of real smearings including all colors, write $C$ for its one-half covariance and $R$ for its reflected covariance between halves. Both halves have covariance $C$ by the Euclidean reflection symmetry just proved; the displayed current formula gives $R\ge0$. The reflected pairing of exponentials at real coefficient vectors $s,t$ has kernel

$$
\exp[-s^TCs/2-t^TCt/2]\,\exp(s^TRt).
$$

This kernel is positive semidefinite by the exponential series and the tensor powers of the Gram form $s^TRt$. Exponentials span a dense subspace of $L^2$ of the finite Gaussian law, including in the singular case: the Fourier transform of any orthogonal $L^2$ density against that finite measure vanishes identically, so the corresponding finite measure is zero. Cauchy–Schwarz in the ordinary joint law extends the reflected inequality to bounded continuous cylinder functions. In particular it holds for the conjugation-invariant functions that already define gauge-invariant compact observables. Joint convergence in distribution and boundedness give

$$
\lim_{\substack{N\to\infty,\ 6\mid N\\a=\ell/N}}
\lim_{g\downarrow0}
\mathbb E_{g,0}\big[(\Theta F)F\big]\ \ge0 ,
$$

where $\Theta$ includes complex conjugation and either lattice time reflection, and $F$ is the same fixed bounded invariant function evaluated on the smeared compact plaquettes above.

For the displayed $23$-plane test write $C,R$ for the respective one-color scalar covariances, so $C\ge R>0$. Take the invariant function of its three-component Pauli vector $v$ equal to $e^{-|v|^2}$ and subtract its limiting mean $(1+2C)^{-3/2}$. The reflected form in the ordered limit is then strictly positive,

$$
\big[(1+2C)^2-4R^2\big]^{-3/2}-(1+2C)^{-3}>0 .
$$

This follows by diagonalizing the two-variable Gaussian in each independent color, with eigenvalues $C+R,C-R$. The physical coupling trajectory, fermionic sources, and supercharges are outside this ordered Gaussian statement.

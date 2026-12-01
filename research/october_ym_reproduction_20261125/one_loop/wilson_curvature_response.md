# The curvature kernel of the measured Wilson determinant

In the October $SU(2)$ starting construction fix unit blocking penalty, inverse correction zero and smoothing index four. The theorem `su2_wilson_curvature_response` produces one clip $p$, one metric record $B$, one attached path record $R$ and one $D\ge0$. Their choice precedes the block side $L$. At **every** positive torus side the action of this path record agrees with the Wilson action at the identity in derivatives of orders zero through four. [Closed Lean statement](OctoberHessianWard.lean) · [October starting-action supplier](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Shape/Scaled.lean#L270)

For fixed ordered color labels, let $H(k)$ denote the four-by-four link-direction matrix of volume-normalized Hessians after the internal momentum integral, as recovered from the physical tori. Here $k$ is a real external momentum in lattice units. October's quadratic action coefficient `profitable` equals $H(k)/2$. Write $q(k)$ for the column of forward differences, with component $e^{ik_\mu}-1$ in direction $\mu$. The two exact identities are

$$
 q(-k)^{\mathsf T}H(k)=0,\qquad H(k)q(k)=0.
$$

At finite period, varying a site gauge transformation gives a term from the Hessian acting on a gradient and a term from the first derivative acting on the nonlinear part of that transformation. The latter vanishes at the identity by constant-color invariance and simplicity of the Lie algebra. On the Fourier directions of the Hessian the forward difference has momenta $-k,+k$ in its two slots. Dividing by the volume, passing to a common sequence of external grid representatives, and taking the finite direction sum through its limit proves both displayed identities. Slot exchange also exchanges the two colors. Unsigned permutations of the coordinate axes are available for this determinant. [Source first derivative and gauge invariance](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Spectral/AuxReferences.lean#L150) · [Fourier Ward identity](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Ward.lean#L486)

Differentiation of the second Ward identity at zero gives $iH_{\mu\nu}(0)=0$ for each pair of component labels, by taking the derivative in direction $\nu$. A second differentiation, now in directions $\nu,\rho$, gives
$$
 \partial_\rho H_{\mu\nu}(0)+\partial_\nu H_{\mu\rho}(0)=0 .
$$
The first Ward identity likewise gives
$$
 \partial_\rho H_{\mu\nu}(0)+\partial_\mu H_{\rho\nu}(0)=0 .
$$
Together these imply complete antisymmetry of the first derivative in its three direction labels. When the labels are distinct, the unsigned lattice permutation exchanging $\rho$ and $\nu$ while fixing $\mu$ gives equality of the two derivatives in the first displayed sum. Thus each is zero. Complete antisymmetry gives the same conclusion for coincident labels. These identities establish the two missing orders at zero momentum required by the two-leg division theorem. [October jet calculation](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Films/LeadingRay.lean#L336)

For a real link momentum $k$, let $d(k)$ be the six-by-four lattice curl, the matrix of exterior multiplication by $q(k)$ in the ordered plaquette basis. At each $L$ the source constructs real displacement coefficients $V$ with Fourier transform $\widehat V(k)$ on ordered pairs of plaquettes and the chosen colors. It gives the entire physical matrix,

$$
 H(k)=2\,d(-k)^{\mathsf T}\widehat V(k)d(k).
$$

For the joint-symbol strip $z>0$ and cap $K$, the theorem supplies $\eta>0$ and $M\ge0$ with $\eta\le z/2$. For each pair of plaquettes and color labels the coefficients obey
$$
 \sum_{\substack{x\in\mathbb Z^4\\\mathrm{plaquette\ displacements}}}
 e^{\eta |x|_1}|V(x)|\le KM.
$$
At every displacement and fixed pair of plaquettes their color tensor is invariant under simultaneous adjoint rotations. Displacements label the terms in a Fourier series for the kernel. This factorization holds also at $k=0$. [Two-leg division](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/ManyLegs.lean#L571) · [Real and invariant coefficients](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Pathways.lean#L142)

The division starts with an exact Fourier identity. Put $z_0=e^{ik_\mu}$ for this calculation. For an integer mode $a$ the quotient by the forward difference is the Laurent polynomial
$$
 \frac{z_0^a-1}{z_0-1}
 =
 \begin{cases}
 \displaystyle\sum_{\substack{j=0,\ldots,a-1\\\mathrm{Fourier\ powers}}} z_0^j,&a>0,\\
 0,&a=0,\\
 \displaystyle-\sum_{\substack{j=a,\ldots,-1\\\mathrm{Fourier\ powers}}} z_0^j,&a<0 .
 \end{cases}
$$
The polynomial gives the value $a$ at $z_0=1$. On the narrowed strip $\tau=\sigma/4$, its contribution to division of a Fourier mode of displacement $x$ has norm at most $|x|_1e^{\tau |x|_1}$. Since $\tau |x|_1\le e^{\tau|x|_1}$, October's weighted Fourier estimate gives the divided function the cap
$$
 \frac{K}{\tau}\left[2\frac{1+\tau}{\tau}\right]^4
$$
for four independent angle coordinates. The two momenta sum to zero, so the second curl must be lifted compatibly with the first. In `bothleg`, the first lift $X$ gives the required first curl. A second lift of its contraction produces a correction `cob 2 missing D`; subtracting this from $X$ fixes the other Ward condition and preserves its first curl by $d^2=0$ in the cochain complex. The proof then lifts the remaining independent leg. The actual two-leg norm and narrowed strip in the theorem come from the complete source induction. [Single-coordinate division](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/Koszul.lean#L88) · [Compatible correction](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/Lift/ManyLegs.lean#L617)

On this same path record write $\alpha_b(L)$ for the quadratic coefficient of the transverse axial response in unit color $b$. At fixed $L$ it is the limit of the zero/first momentum difference divided by $(2\pi/n)^2$, along **every** divergent sequence of torus sides $n$. The source metric makes its three color generators orthonormal and gives the real adjoint-square trace $-8$. Consequently
$$
 \left|\alpha_b(L)+\frac{11}{3\pi^2}\log L\right|\le D .
$$
The strengthened theorem gives the joint width $c/L$ and the curvature weight $c/(65536L)$, with one $c>0$ before $L$. The polynomial price and the equal-period limit are derived in the [scale-dependent estimate](uniform_hessian_locality.md). The two-link coefficient, its Ward identities, and the curvature kernel belong to the pure gauge and ghost determinant at one loop. [Measured coefficient](finite_hessian_recovery.md) · [Source metric and adjoint calculation](OctoberSU2Slope.lean) · [Independent scope review](hessian_ward_review.md)

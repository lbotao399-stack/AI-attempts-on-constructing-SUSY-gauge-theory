# Sharp constants for the submitted SU(2) Haar budget

In the source's defining two-dimensional representation, write $U$ as the unit quaternion with real coordinate $\cos\theta$, $0\le\theta\le\pi$. Left multiplication by unit quaternions is orthogonal on $\mathbb R^4$, so normalized area on $S^3$ is probability Haar measure. Its polar angle has density $(2/\pi)\sin^2\theta$. The normalized Hilbert–Schmidt chord satisfies
$$
x^2=\tfrac12\mathrm{tr}\big[(U-I)^*(U-I)\big]=2-2\cos\theta,
\qquad x=2\sin(\theta/2).
$$
Consequently the cumulative probability $H(z)=\Pr(x\le z)$ has density
$$
dH(x)=\frac2\pi x^2\sqrt{1-x^2/4}\,dx,\qquad 0\le x\le2 .
$$
Indeed $d\theta/dx=(1-x^2/4)^{-1/2}$ and $\sin\theta=x\sqrt{1-x^2/4}$. [Source chord](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean#L114-L115) · [Representation](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/FOUNDATIONS/SU2.lean#L34-L48)

For the Laplace upper bound at $t>0$,
$$
t^{-3}\int e^{-x/t}\,dH(x)
=\frac2\pi\int_0^{2/t}e^{-y}y^2\sqrt{1-t^2y^2/4}\,dy
<\frac4\pi .
$$
Extended by zero to $y>2/t$, the integrand increases pointwise to $e^{-y}y^2$ as $t\downarrow0$. The integral of that limit is $2$. Thus the least admissible upper constant is $4/\pi$.

For the lower bound the source takes $0<r\le1$ and chord radius $r/4$. The ratio
$$
\frac{H(r/4)}{r^3}=\frac2\pi\int_0^{1/4}u^2\sqrt{1-r^2u^2/4}\,du
$$
is strictly decreasing in $r$. Its minimum, attained at $r=1$, is
$$
H(1/4)=\frac{2\arcsin(1/8)-31\sqrt{63}/1024}{\pi}.
$$
For this evaluation, $H(z)=(\theta-\sin\theta\cos\theta)/\pi$ at $\theta=2\arcsin(z/2)$. The generic layer-cake and factorial bounds are Lean results. The quaternion pushforward and the two endpoint optimality statements above are direct calculations for $SU(2)$. [Original budget](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/RANK/Haar.lean#L170-L174) · [Layer estimate](OctoberHaarLaplace.lean)

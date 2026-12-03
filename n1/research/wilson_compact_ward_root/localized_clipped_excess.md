# A localized Wilson spinor gives a lower bound on the clipping excess

Derived by OpenAI Codex, internal mathematical researcher, with a parallel construction and checks by the coordinating OpenAI Codex, 3 December 2026. Use the original Wilson matrix $D_m=D_0+mI$ at bare mass $m$, the thermal seam, $3\mid N$, volume $V=N^4$ and $\beta=4\log N$. Use the charge-normalized physical partition $Z_m$ and clipping partition $Z_{\rm clip}(d)$ of [the direct signed bound](clipped_slice_normalization.md). For $-d\le m\le d/2$ in the bare cap and sufficiently large periods, there are positive constants $c,C$, independent of $m,N$, such that
$$
 \begin{array}{ll}
 e^{-C N^{4/3}\log N}\le Z_{\rm clip}(d)/Z_m-1\le e^{-c N^{4/3}\log N},
     &d=N^{-2/3},\\[2mm]
 e^{-C N^4\log N}\le Z_{\rm clip}(d)/Z_m-1\le e^{-c N^4\log N},
     &d=1/(2N^2).
 \end{array}                                                        \tag{1}
$$
The lower bounds concern the actual partition difference. They follow by forcing a small singular value of the full Wilson matrix.

## A spinor supported inside a cube

Use a lattice cube with coordinates $0,\ldots,L$ in each direction, with $L\le N-2$ and the temporal spin seam outside its interior. In rescaled coordinates $s_\mu=x_\mu/L$ let $h(s)=s^2(1-s)^2$ for $0\le s\le1$ and zero otherwise. Write $f(s)$ for the product of the four factors $h(s_\mu)$. Choose a charged unit color vector on which rotations about the third axis of adjoint color act by $e^{i\theta}$ at rotation angle $\theta$. Choose a unit Euclidean spinor $v$ satisfying
$$
 \gamma_2v=i\gamma_1v,\qquad \gamma_0v=i\gamma_3v .
$$
The commuting involutions $-i\gamma_1\gamma_2,-i\gamma_3\gamma_0$ have a common $+1$ space of dimension one. The trace of the product of their positive spectral projections is one by the Clifford traces. Multiply $f$ by the chosen constant color and spin vectors, then normalize in lattice $\ell^2$ to obtain $\psi$.

On an internal forward link in direction $\mu$ use the charged phase $z_\mu=(1+i\theta_\mu/2)/(1-i\theta_\mu/2)$. Use $\ell=h'/h$ wherever $h>0$ and zero elsewhere. Its four real parameters are
$$
 (\theta_1,\theta_2,\theta_3,\theta_0)=
 L^{-1}(-\ell(s_2),\ell(s_1),-\ell(s_0),\ell(s_3)).
$$
Every phase has a fundamental $SU(2)$ lift. Each parameter depends only on the paired direction, so incoming and outgoing links along its own axis have the same forward phase. Terms from outside the cube have zero spinor input at its boundary. At exterior output sites every neighbor also has zero spinor input.

The scalar estimates below use the ordinary first derivative $\partial_\mu$ in the rescaled coordinate. Since $h'$ is globally Lipschitz,
$$
 \left|f(s\pm e_\mu/L)- f(s)\mp L^{-1}\partial_\mu f(s)\right|
 \le C L^{-2}.
$$
Here $e_\mu$ is the unit coordinate increment. In the interior $h'^2/h=4(1-2s)^2\le4$. By the product form and the fact that $\theta_\mu$ uses the partner coordinate, uniformly including the zero extension,
$$
 |\theta_\mu|^2 |f|\le C L^{-2},\qquad
 |\theta_\mu\partial_\mu f|\le C L^{-1}.
$$
Write $f_+,f_-$ for the adjacent scalar values in this direction. The Wilson half-Laplacian summand is $f-(\operatorname{Re}z_\mu)(f_++f_-)/2-i(\operatorname{Im}z_\mu)(f_+-f_-)/2$. Its absolute value is at most $C L^{-2}$. The corresponding centered difference is $(\operatorname{Re}z_\mu)(f_+-f_-)/2+i(\operatorname{Im}z_\mu)(f_++f_-)/2$. Its difference from $L^{-1}\partial_\mu f+i\theta_\mu f$ is at most $C L^{-2}$. Indeed $|z_\mu-1|\le|\theta_\mu|$ and $|z_\mu-1-i\theta_\mu|=\theta_\mu^2/(2|1-i\theta_\mu/2|)\le\theta_\mu^2/2$. At a zero of $h$, both $h$ and $h'$ vanish.

The sum of the four leading centered differences times the respective $\gamma_\mu v$ vanishes. In the first two directions it is
$$
 L^{-1}\big[\gamma_1(\partial_1 f-i\partial_2 f)
          +\gamma_2(\partial_2 f+i\partial_1 f)\big]v=0.
$$
The second pair obeys the same identity with $(3,0)$. Thus $D_0$ applied to the unnormalized spinor is bounded by $C L^{-2}$ at each of at most $(L+1)^4$ sites. Its input norm is at least $c L^2$, by the sites with all coordinates between $L/4$ and $3L/4$. After normalization,
$$
 \|D_0\psi\|\le C/L^2,\qquad
 \operatorname{Re}\langle\psi,D_0\psi\rangle
 \ge4(1-\cos(\pi/L))\ge8/L^2.                                     \tag{2}
$$
For the lower bound, each covariant bond energy dominates the energy of its scalar amplitude difference. The scalar Dirichlet half-Laplacian on the interior sites $1,\ldots,L-1$ has lowest eigenvalue $1-\cos(\pi/L)$ in each coordinate.

Choose $L=\lceil K/\sqrt d\rceil$ with a fixed $K\ge3$ so large that $C/K^2\le1/8$ and $C^2/K^2\le8$, using the constant in (2). At $m=-d$ one has
$$
 \begin{aligned}
 \|(D_0-d)\psi\|^2
 &\le d^2-16d/L^2+C^2/L^4
 \le d^2-8d/L^2
 \le [1-8/(K+1)^2]d^2 .
 \end{aligned}
$$
At $m=d/2$ the norm is at most $5d/8$. Convexity of the norm in real $m$ therefore gives $\|D_m\psi\|\le(1-2\eta)d$ on the whole interval for some fixed $0<\eta<1/8$. The cube fits for $d=N^{-2/3}$ at sufficiently large $N$.

## Forcing the small singular value in the clipped measure

The clipped probability has density proportional to $H_d e^{-\beta E}$, where $H_d$ is the product of the paired singular values clipped from below at $d$. Freeze all but one link and maximize $H_d$ on this link fiber. By [the supporting-cofactor calculation](clipped_slice_normalization.md), one scalar polynomial $p$ of degree at most $24$ on the link satisfies $|p|\le H_d$ and $\max |p|=\max H_d$ there. On any fundamental chord ball of radius $0<r<1$, the [stereographic polynomial estimate](positive_slice_ward.md) bounds the Haar integral of $|p|$ below by $c r^{51}\max|p|$. Translation of the ball center acts orthogonally on quaternion coordinates and preserves the degree. The one-link Wilson density has maximum to minimum ratio at most $e^{12\beta}$. Consequently the conditional clipped probability of this prescribed ball is at least $c r^{51}e^{-12\beta}$, uniformly in the exterior and ball center.

Force each internal link of the trial cube to lie in the fundamental chord ball of radius $r=\eta d/16$ about its prescribed lift. Its change in adjoint operator norm is at most $2r$, by the conjugation formula. In the Wilson stencil each of the eight oriented shifts has an orthogonal spin projection of norm one. Hence the change in $D_m\psi$ has norm at most $16r$. Arbitrary exterior links give the same test because the section vanishes on the cube boundary. Every forced configuration then has a singular value at most $(1-\eta)d$. Since $|p_m|/H_d$ is the product over pairs of $\sigma/\max(d,\sigma)$, the excess $H_d-p_m$ is at least $\eta H_d$ there, independently of the Pfaffian sign.

There are at most $4(L+1)^4$ internal links. Iterating the conditional ball lower bound gives
$$
 \frac{Z_{\rm clip}(d)}{Z_m}-1
 \ge \eta\,\frac{Z_{\rm clip}(d)}{Z_m}
     (c r^{51}e^{-12\beta})^{4(L+1)^4}
 \ge \exp[-C d^{-2}(1+\beta+\log(1/d))] .                           \tag{3}
$$
Here $Z_m>0$ and $Z_{\rm clip}(d)\ge Z_m$. With $d=N^{-2/3}$, $\beta+\log(1/d)=(14/3)\log N$.

For $d=1/(2N^2)$ use the whole torus. At each $-d\le m<0$ the [original homogeneous Wilson construction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/negative_mass_zero_pair.md) has an exact null vector at the physical spin seam. Only its initial homogeneous kernel is needed. At $0\le m\le d/2$ use identity spatial links and a temporal seam link with fundamental holonomy $i\sigma_3$ on every spatial line. The temporal adjoint rotation is minus the identity on the two transverse colors, compensating the antiperiodic spin seam there. A constant spinor of either color has $\|D_m\psi\|=m\le d/2$. Force the $4V$ links around the corresponding field with the same radius $r$. The proof of (3) then gives $\exp[-C V(1+\beta+\log(1/d))]$. The upper bounds in (1) follow from the direct normalization theorem. The excess is strictly positive in these mass intervals. Its size supplies no sign for a mixed-current expectation.

More generally take $d=C_0N^{-\alpha}$ with fixed $C_0,\alpha>0$, in the same mass interval. Uniformly in $m$ there exist constants $C>c>0$, allowed to depend on $C_0,\alpha$, such that
$$
 e^{-C N^{\min(4,2\alpha)}\log N}
 \le Z_{\rm clip}(d)/Z_m-1
 \le e^{-c N^{\min(4,2\alpha)}\log N}.
$$
For $\alpha<2$, $L\le N-2$ eventually and (3) has $d^{-2}=C_0^{-2}N^{2\alpha}$. For $\alpha\ge2$ the whole-torus construction costs $4N^4$ links. In both cases $\beta+\log(1/d)=(4+\alpha)\log N-\log C_0$. The upper bound follows by inserting $2d$ in the four-dimensional kinetic estimate for the clipped probability. Its size factor is $\min(N^4,N^{2\alpha}/(4C_0^2))$, and its logarithmic factor is bounded below by $(\alpha/2)\log N$ for all sufficiently large $N$. The polynomial prefactors are absorbed by decreasing $c$.

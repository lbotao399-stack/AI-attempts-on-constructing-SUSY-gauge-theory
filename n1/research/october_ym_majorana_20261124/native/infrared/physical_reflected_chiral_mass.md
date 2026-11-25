# A nonzero physical-time reflected chiral mass norm in both native laws

Use the original periodic massless adjoint Majorana vacuum on the cubic physical torus of period $\ell$, either native action, and $a=\ell/N$ with $3\mid N$. All couplings $g>0$ are allowed. There is one fixed real smooth nonnegative time profile $f$, supported strictly within $0<t<\ell/2$ and constant in space, with the following property. For each chirality $\epsilon=\pm1$, use the original physical continuum mass bilinear $O_\epsilon(f)$ and its separated product prescription of [the chiral pair, §6](../../../../chiral_pair.md#6-a-cutoff-independent-lower-bound-for-opposite-chiralities). For site or link time reflection $\Theta$, all sufficiently large $N$ and any $z,w\in\mathbb C$,

$$
 \left\langle\Theta[z+wO_\epsilon(f)]\,[z+wO_\epsilon(f)]\right\rangle_{g,0}
 \ \ge\ |z|^2+\frac{\ell^2}{13824}|w|^2 .                          \tag{1}
$$

The positive-time support and its reflected image remain a fixed physical distance apart. The bound retains the true massless vacuum normalization. It applies on every fixed physical logarithmic running trajectory and requires no bound on the second singular energy.

**Reflection and the neutral pairing.** Writing the Majorana row as $\bar\lambda=\lambda^T C$, the Euclidean reflected adjoint interchanges the column and row with the temporal Clifford matrix $\gamma_0$ and reverses the order of odd factors. Thus the mass blade $P_\epsilon=(1+\epsilon\gamma_5)/2$ transforms to $\gamma_0P_\epsilon^\dagger\gamma_0=P_{-\epsilon}$. In particular $\Theta O_\epsilon(f)=O_{-\epsilon}(f\circ\theta)$ for these real profiles, where $\theta t=-t$ for site reflection and $\theta t=a-t$ for link reflection. This calculation preserves the order $\bar\lambda,\lambda$ after reversal. The expectations of either one-point mass are zero by the quaternionic index selection rule. On invertible fields the mixed contribution to the squared norm is the nonnegative kernel measure

$$
 \frac12\,\big|D_\epsilon^{-1}(x,y)\big|_{\rm HS}^2\,d^4x\,d^4y
$$

off the diagonal, times the original positive vacuum density. Here $D_\epsilon^{-1}$ is the physical unshifted inverse block with output chirality $\epsilon$, and the fiber Hilbert–Schmidt norm uses the physical spin/color metrics. Its measure integrated against $f(x)f(\theta y)$ is precisely the invertible contribution to $\langle O_\epsilon(f)O_{-\epsilon}(f\circ\theta)\rangle$. At balanced four-dimensional kernels the unnormalized saturated contribution is nonnegative by the two kernel Grams. All other kernels contribute zero. We may therefore take the lower bound using only invertible fields, which have full vacuum probability.

**Moving the cube and collar to opposite time halves.** Use the 81 disjoint cubes $C_j$ of side $\ell/3$ and their collars $E_j$ at distances from $C_j$ between $\ell/12$ and $\ell/4$. On each invertible field the original twisted zero-mode test, followed by quaternionic doubling of the corresponding singular values, gives

$$
 \frac12\sum_{j\;\mathrm{partition\ cubes}}
    \|\mathbf1_{C_j}D_\epsilon^{-1}\mathbf1_{E_j}\|_{\rm HS}^2
                      \ \ge\ \frac{\ell^2}{36} .                     \tag{2}
$$

This is the fieldwise sum before taking the translation average in the cited proof. The cubes are disjoint at the output, and every pair appearing here has torus distance at least $\ell/12$. The joint kernel measure of that separated set is consequently at least $\ell^2/36$. For every such pair some one of its four coordinate separations on the period circle is at least $d=\ell/24$.

Put $\eta=d/8$. Choose $0\le f\le1$ equal to one on $[\eta,\ell/2-\eta]$ and supported in $(\eta/2,\ell/2-\eta/2)$. For two points on the time circle separated by cyclic distance at least $d$, simultaneous translations placing the first in the positive half and the second in the negative half occupy an interval of length at least $d$. Trimming by the two plateau margins and moving the link reflection plane costs at most $2\eta+a$ in this length: for relative separation at most half the circle the untrimmed interval has exactly that relative separation, and after reflection-center displacement its cyclic distance changes by at most $a$. Counting translations on the mesh loses at most $2a$ further length. Thus for $a\le d/8$ at least $1/96=d/(4\ell)$ of the $N$ simultaneous translations have both factors $f(x+ja), f(\theta(y+ja))$ equal to one. The bound applies to either reflection. Applying this in whichever coordinate has cyclic separation at least $d$ gives a pointwise lower $1/96$ for the sum, over the four coordinate choices, of those translation-averaged profile products on the separated set of (2).

In the true vacuum, mesh translations are symmetries. Proper even permutations of the four coordinates preserve either original periodic action and are transitive on the choices of the temporal coordinate. They preserve chirality, the Haar measure, all admissible components and the Dirac heat and inverse factors. For the based-plaquette action the order reversal of two positively oriented plane steps negates the based skew plaquette, which preserves its squared-filter norm. Thus after integrating the preceding pointwise lower against the separated inverse kernel and the true vacuum, each of the four fully extended nonnegative profile integrals has the same value. Equations (1)–(2) follow from $\ell^2/(36\cdot96\cdot4)=\ell^2/13824$, including the nonnegative exact-kernel contribution. The separate version of (2) for the inverse with input energy at most $108/\ell$ has right-hand side $\ell^2/144$ in the cited proof. The same covering therefore bounds that separately measured reflected-slab half-trace below by $\ell^2/55296$.

The two-dimensional complex space in (1) contains a physical gluino insertion with identically zero one-point function and a strictly positive uniform reflected norm. Each norm is finite at fixed cutoff. Uniform upper bounds and mixed reflected forms for arbitrary combinations of other source words are additional requirements for the full temporal source hierarchy.

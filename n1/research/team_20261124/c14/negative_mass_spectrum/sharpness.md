# Sharpness of the auxiliary partition cost in the ordered weak-coupling limit

For the actual comparison partition $Z_*$ of the [slice construction](reduction.md), one can complement its upper bound by a lower bound **after the gauge integration**. Fix a cubic thermal torus $N^4$, $N\ge3$, $V=N^4$, and a negative physical mass $-t$ with $0<t\le1/2592$. Set $\mu=128/V$, $u=t+\mu$, so $0<u<2$. Write $\beta=4/g^2$. Holding $N,t$ fixed in the $\beta$ limit, we prove
$$
 \liminf_{\beta\to\infty}\log\frac{Z_*}{Z_{-t}}
 \ \ge\ \frac{Nu}{57}\max\!\left(1,\frac{N\sqrt u}{2\pi}\right)^3
 \ \ge\ \frac{Vu^{5/2}}{456\pi^3}. \tag{1}
$$
This is a bound on the price of this auxiliary measure. The [main proof](README.md) treats the different question of the original signed functional norm.

## A continuous comparison from below

Choose a continuous real $f$ on $[0,\infty)$ which is one on $[0,2u]$, decreases linearly from one to zero on $[2u,3u]$, and is zero on $[3u,\infty)$. Define $B_{\rm lo}=2u f(W_{\rm sp})$ on each slice using the same spin extension and put $D_{\rm lo}=D_W(-t)+B_{\rm lo}$. This is a continuous function of the finite link configuration by continuous spectral calculus. Its Hermitian part is strictly positive. In the plateau $W_{\rm sp}-t+2u\ge t+2\mu$, and outside it $W_{\rm sp}-t\ge 2u-t>0$; in both cases add the positive temporal form. Thus its oriented normalized Pfaffian $p_{\rm lo}$ is positive as in the [reduction](reduction.md).

The two shifts satisfy $0\le B_{\rm lo}\le B$ and are simultaneous functions of the same spatial matrix. The canonical middle-factor occupation formula therefore orders the bounded Fock multiplication operators $F_{\rm lo}\le F_*$ pointwise. The common kinetic sandwich and min–max order their physical transfer eigenvalues and give $Z_{\rm lo}\le Z_*$ at every $\beta$. This comparison permits taking the weak-coupling limit of the continuous auxiliary density without presuming continuity of the sharp spectral projector.

## A uniform bound on the entire flat set

On a fundamental-flat link configuration the fundamental holonomies commute. Diagonalizing their adjoints and using a parallel frame on the cover reduces the operators to free Fourier matrices on the three holonomy-shifted color grids, including the antiperiodic temporal seam. Write $W=\sum_{\nu=0}^3(1-\cos p_\nu)$, $W_{\rm sp}=\sum_{i=1}^3(1-\cos p_i)$ and $S=\sum_\nu\sin^2 p_\nu$. On each color and momentum the physical Dirac matrix is $(W-t)I+i\sum_\nu\gamma_\nu\sin p_\nu$. Its spin determinant is $[(W-t)^2+S]^2$. If $S=0$ then $W\in\{0,2,4,6,8\}$, so the physical matrix is invertible for the specified $t$. Its normalized Pfaffian is also strictly positive throughout the flat set: a periodic gauge change describes each flat connection by its commuting seam holonomies, and they deform jointly to the identity within a common maximal torus. The Pfaffian has no zeros on this path. At trivial holonomy it is positive by continuation from positive mass to $-t$. If the mass passes zero, the trivial temporal holonomy with the thermal spin sign excludes the constant four-momentum mode, and $S=0$, $W=0$ would require exactly that mode. These gauge changes have unit determinant on the Grassmann fibers.

Set $f_p=f(W_{\rm sp})$. Taking the positive Pfaffian square root gives exactly one copy per spin-reduced color and momentum of the following log ratio:
$$
 \log(p_{\rm lo}/p_{-t})
 =\sum_{\rm color,p}
 \log\!\left(1+
 \frac{4u f_p(W-t+u f_p)}{(W-t)^2+S}\right). \tag{2}
$$
Each term is nonnegative. On the plateau $W-t+u=W+\mu$. In the transition region $W\ge W_{\rm sp}\ge 2u>t$, while off the support the logarithm is zero.

Every set of commuting $SU(2)$ holonomies fixes a common real neutral line in the adjoint representation. On this line alone the spatial grids are periodic and the temporal grid is antiperiodic without further shifts. Choose all spatial representatives $|n_i|\le\lfloor N\sqrt u/(2\pi)\rfloor$. They are distinct since $\sqrt u<\pi$. Each component obeys $|p_i|\le\sqrt u$ and $W_{\rm sp}\le3u/2$, so $f_p=1$. The number of choices on each axis is at least $\max(1,N\sqrt u/(2\pi))$. The temporal half circle where $1-\cos p_0\ge1$ contains at least $\lfloor N/2\rfloor\ge N/3$ grid points. For each selected mode $W+\mu\ge1$, $(W-t)^2+S\le68$, and the log in (2) is at least $\log(1+u/17)\ge u/(17+u)\ge u/19$. Multiplying these counts proves the first right-hand side of (1) on **every** fundamental-flat field.

## Return to the thermal gauge integrals

Let $\nu_\beta$ be the normalized pure Wilson gauge measure. At fixed $N$ its configuration space is compact; the continuous nonnegative Wilson gauge action has precisely the fundamental-flat configurations as minimizers. Every neighborhood of the identity has positive product Haar mass. For the complement of any neighborhood of the flat set, the action has a strictly positive minimum there; integrating over a neighborhood of identity where the action is less than half that minimum proves concentration as $\beta\to\infty$. Thus every weak limit of $\nu_\beta$ is supported on the flat set. No particular probability distribution of flat holonomies is required.

For the canonical thermal normalizations, $Z_{\rm lo}/Z_{-t}=(\int p_{\rm lo}\,d\nu_\beta)/(\int p_{-t}\,d\nu_\beta)$. Both Pfaffian functions are continuous, and $p_{-t}$ has a strictly positive minimum on the compact flat set. Every subsequential limiting ratio is therefore bounded below by the exponential of the right-hand side of (1), using the pointwise flat inequality (2). Finally $Z_*\ge Z_{\rm lo}$ gives (1). The comparison makes no assumption about the sign of $p_{-t}$ off the flat set.

In conjunction with (5) of the [upper bound](reduction.md), (1) shows that $\sup_{\beta>0}Z_*/Z_{-t}$ cannot stay bounded along mass and volume sequences for which $Vu^{5/2}$ diverges. It leaves open the behavior on a prescribed simultaneous running-coupling sequence. It also leaves open the signed average-sign problem itself: a large cost for this auxiliary normalizer may accompany an accurately normalized true functional.

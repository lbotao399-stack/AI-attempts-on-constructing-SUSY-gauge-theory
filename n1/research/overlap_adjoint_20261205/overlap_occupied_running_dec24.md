# Running on all subintervals of the tuned histories

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input [trajectory (1)–(9)](overlap_occupied_trajectory_dec24.md)
through **9ac2ddbcbe3ac4e733c95f24bc6a7128b9935aa2**.
We use the gauge portion of [November Proposition
122.1, pp. 991–994, (122.6)–(122.7)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The single-step bound with error $d_g$ in screening
§5, by itself, would allow a persistent error of
$d_g/\log L$ in the slope at fixed $L$.

## 1. Transferring the gauge endpoint estimate

The rows used to define $u_{g,j}$ are the Wilson
rows of Theorems 8.1 and 9.1 with constant smoothing
index $J\ge6$ and sufficiently large odd $L$.
The microscopic collar entered the startup array
after its linear price shift. No occupied determinant,
wave or correction feeds back into these classical
or loop **row prescriptions**. Gauge loop remainders
have zero curvature multiplier and first momentum
derivatives at the origin by Theorem 9.1. The
terminal kinetic readings of the actual integrals
are separate. Thus the endpoint comparison in
(122.6)–(122.7) uses precisely the same background,
frame completion, noise comparison and Hessian
as here. We detail the group dependence and the
limits in that application.

Use the transverse response $P_j(d)$ of §122.2
with unit polarization in direction one and
opposite momenta $\pm t e_0$. This is the
$t^2$ coefficient of the per-site mixed
Hessian of the gauge-completed classical
half log determinant minus the ghost log
determinant, restricted to $|p_3|>d$,
after the auxiliary period limit. This
auxiliary periodic determinant is only a
calculation of the gauge prescription.
At fixed $d>0$ the flat inverses are bounded
on the retained zone and the external shifts
preserve it. With $r=|p|$ and $\omega=p/r$,
the homogeneous integrand in the proof of
(122.6) is
$$
     \frac{4 C_A}{r^4}
            (\omega_1^2-4\omega_1^2\omega_0^2-1).
$$
Here $C_A=8$ in the metric of screening §1:
$-\mathrm i\operatorname{ad}(\mathrm i\sigma_3)$
has eigenvalues $0,2,-2$. The estimate (9.44)
of Lemma 9.5 for the completed vector and ghost
symbols uses the same real simple Lie algebra
and normalized metric. The error after two
momentum derivatives is bounded by
$C(r^{-3}+\mu^2r^{-6})$ when $r\ge C_*\mu$,
where $\mu$ is the auxiliary mass of (9.38).
First take $\mu$ to zero at fixed positive
$r$, leaving an integrable $Cr^{-3}$ error.
The angular averages of $\omega_1^2$ and
$\omega_1^2\omega_0^2$ are $1/4$ and $1/24$.
The log coefficient is therefore
$$
 \frac{2\pi^2}{(2\pi)^4}\,4 C_A
       \left(\frac14-\frac4{24}-1\right)
                =-\frac{11}{3\pi^2}.
$$
The difference of the slab and radial cuts
on a shell of scale $r\ge d$ costs at most
$C d/r$ by its volume $Cdr^3$. Summing the
dyadic shells and using the common bounds
away from the pole gives
$$
 H_j(d)=P_j(d)+\frac{11}{3\pi^2}\log(1/d),\qquad
                 |H_j(d)|\le C_g\quad(0<d\le1).                     \tag{1}
$$

For the determinant elimination on pp. 992–994
the coarse cut uses $\operatorname{dist}(p_3,2\pi
\mathbb Z)>\rho$, the fine cut uses
$\operatorname{dist}(Lp_3,2\pi\mathbb Z)>\rho$.
They select the same translations by a coarse
cell. The centered lift of the test wave
is invariant in this direction. At flat and
first background order there are no cross
blocks between the two parts. Thus the two
block eliminations through second order use
the same restricted spaces. The first uses
the invertible slice completion of (9.9);
the fine gauge shear contributes the
determinant ratio canceled by the ghost,
and the Schur complement is the coarse
completed Hessian by the stationary equality
through degree four. The second uses the
predicted coarse background. Subtracting
the linearized prediction from the coarse
fluctuation leaves the constant bond precision,
and the coarse gauge Jacobian cancels its
ghost. These determinant identities are
real finite-dimensional identities on each
retained set and use no matter multiplicities.
The difference in the two coarse background
variations is $-\alpha^{-1}K_0(te_0)$ on
the test, bounded by $C_L t^2$ by Theorem
8.1. At fixed cut the joint Ward identity
in direction one makes the mixed response
with a constant simultaneous polarization
zero in the period limit. Therefore this
background change contributes zero to the
quadratic momentum coefficient, as in
the independent-slot comparison on p. 993.

In fine units the principal alias factors
are $L^4 L^{-2}L^{-2}=1$, from the number
of sites, the two amplitudes and the momentum
change. The constant response vanishes by
the cut Ward test; a nonprincipal alias
has two amplitudes of order $t^2$ by
(8.18)–(8.19). At $\rho=Ld$ the difference
of the pulled and native fine cuts is away
from the pole in finitely many shrinking
slabs at fixed $L$. Their contribution
vanishes as $d\downarrow0$. The fixed-output
determinant has a gap, and its uncut response
equals $u_{g,j}$: the inherited and retained
loop remainders have zero quadratic momentum
response and the base precision coefficient
is one. Here the period limit of Theorem 9.1
is taken before differentiation, using the
exponentially small finite-mesh comparison
on allowed plane waves and the continuous
gapped symbols. These check the hypotheses
of the gauge identity preceding (122.7),
$$
        u_{g,j}=\lim_{d\downarrow0}
                       \{P_{j+1}(d)-P_j(Ld)\}.
$$
There is no spin-seam dependence in this
gauge identity.
By (1) and $\ell=11\log L/(3\pi^2)$,
$u_{g,j}+\ell$ is the same difference of
the $H$'s. For any fixed interval start
with $d$ at its fine end and multiply by $L$
at each coarser endpoint. Take the limit at
this fixed interval length after cancellation.
Both surviving $H$'s are bounded by $C_g$,
uniformly in the interval. Hence
$$
   \left|\sum_{\substack{s\le j<s+m\\\mathrm{levels}}}
                          u_{g,j}+m\ell\right|\le2C_g .             \tag{2}
$$

## 2. The actual inverse coupling

Combine (2), the **one-field thermal** result
[screening (8)](overlap_occupied_screening_dec24.md),
and trajectory (4). For $s+m\le N$ this gives
$$
 \boxed{\displaystyle
 \left|\beta_{s+m}-\beta_s-
                \frac3{\pi^2}m\log L\right|
 \le 2C_g+Z_L+
          C_{L,h}\sum_{\substack{s\le j<s+m\\\mathrm{levels}}}
                                 S_{x_j}^{-1}.}                     \tag{3}
$$
In the prescribed $\beta=4/g_{\rm bare}^2$
convention, multiplying the slope per $\log L$
by $2\pi^2$ gives $22/3-4/3=6$. In particular
the error on this reading is at most
$$
  \frac{2\pi^2}{\log L}
     \left(\frac{2C_g+Z_L}{m}
                       +\frac{C_{L,h}}{S_{x_s}}\right).
$$
This controls arbitrarily long intervals starting
arbitrarily far into the ultraviolet by thresholds
independent of $i,N$.

For the whole interval from $s=0$, for $v\ge x$
choose $x$ large enough that
$v(\log S_v)'=2\log\log v/\log v\le1/2$.
Then $S_{x_N}/S_{x_j}\le\sqrt{x_N/x_j}$ and
$$
 \sum_{\substack{0\le j<N\\\mathrm{levels}}}\sqrt{x_N/x_j}
 \le \sqrt{x_N/x}
       +\frac{2\sqrt{x_N}}{\ell}(\sqrt{x_N}-\sqrt x)
 \le 4N
$$
for $x\ge\ell,N\ge1$, since the second term is
$2N\sqrt{x_N}/(\sqrt{x_N}+\sqrt x)$.
Thus (3) yields the finite error bound
$$
 \left|\beta_{\rm bare}
         -\frac3{\pi^2}\log(1/a_N)\right|
 \le \left|x_*-2\kappa-\frac3{\pi^2}\log n_0\right|
        +2 C_g+Z_L+\frac{4 C_{L,h} N}{S_{x_N}}.                    \tag{4}
$$
It follows that
$\beta_{\rm bare}/\log(1/a_N)\to3/\pi^2$
uniformly on the indicated periods. Applying
the same summation from $x_s$ for $m$ steps
gives
$$
 \sum_{\substack{s\le j<s+m\\\mathrm{levels}}}
                S_{x_j}^{-1}\le 4m/S_{x_{s+m}}.
$$
Thus the slope in (3) even converges to
$3/\pi^2$ as $m$ grows uniformly in **all**
starting levels, including zero. Relation
(4) is weaker than a bounded additive
error. The finite target, the full coupled
shift and the exact mass zero were obtained
before taking this limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

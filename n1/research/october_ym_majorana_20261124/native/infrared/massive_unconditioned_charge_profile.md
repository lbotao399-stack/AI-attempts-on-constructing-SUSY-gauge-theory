# Physical signed charge and curvature deviations without fixing a macroscopic charge

Use the [original massive gauge theory](massive_logarithmic_joint_profile.md) with either native action on the physical four-torus, $V=N^4$, $g_N^2=K/\log N$, $0<m_N\le1$, and $g_N^2|\log m_N|\to\alpha\in[0,K]$. Choose an external positive real scale $s_N$ with $Vg_N^2=o(s_N)$ and $s_N=o(V)$. In the **unconditioned** massive probability the pair $(Q_0/s_N,E'/s_N)$ satisfies a good large-deviation principle at speed $s_N/g_N^2$, with rate
$$
 J(\nu,\mu)=\mu(T^4)+2\alpha\|\nu\|_{\rm TV}
       \quad\text{if }\mu\ge8\pi^2|\nu|,
$$
and infinite rate otherwise. There is no restriction on $\nu(T^4)$. For prescribed integer charges $q_N$ with $q_N/s_N\to x\in\mathbb R$, the conditional rate equals
$$
              J(\nu,\mu)-(8\pi^2+2\alpha)|x|
       \quad\text{when additionally }\nu(T^4)=x,
$$
and is infinite if either requirement fails. In particular the true sector of exactly zero net charge allows nonzero signed spatial profiles with equal positive and negative masses, at rate $(8\pi^2+2\alpha)\|\nu\|_{\rm TV}$ after contraction over energy. At fixed physical positive gluino mass, $\alpha=K$.

**Local upper bound and normalization.** Use the [localized index and signed-profile proof](massive_logarithmic_signed_profile.md) on $S_g\le C s_N$. Its lower bound on the full singular count with a fixed smooth physical test $|f|\le1$ is
$$
 n(N^{-1+\gamma})\ge 4\left|\int f\,\mathrm dQ_0\right|-o(s_N)
             \qquad(0<\gamma<1).
$$
Indeed the high-pair error is at most $C_f[(1+S_g)N^{-\gamma}+V/N]=o(s_N)$ at any net charge; a choice of either sign in the supertrace only changes the sign inside the absolute value. The unrestricted positive-chiral count used here bounds *paired* singular states even if this chirality itself contains obligatory ones. The remainder, total-action test and shifted Chern transgression of the joint proof are equally uniform in this sublevel. Thus on weak neighborhoods one obtains the exponent $-J(\nu,\mu)$ before conditioning on the charge. The lost fraction of gauge action needed for the soft Haar estimate can be sent to zero after the cutoff limit. The bound $\|Q_0\|_{\rm TV}+E'(T^4)\le C S_g$ and the soft large-action tail give compact covering and exponential tightness. On an exactly prescribed charge sequence, all weak limits must have total $x$, by the constant test.

For a common comparison of all Haar factors, divide sector integrals by $g_N^d$, $d=9V+3$ in the rooted gauge. The unrestricted original massive partition satisfies
$$
       (g_N^2/s_N)\log(Z_m/g_N^d)\longrightarrow0
$$
by its [true vacuum comparison](massive_logarithmic_sector_rate.md). Indeed the independent-plaquette upper costs $CV+12|\log g_N|$ after this division. The charge-zero lower costs at most $C V+C(|\log g_N|+\log N)$ by the mass-derivative estimate and true vacuum trial. These are all $o(s_N/g_N^2)$.

**Lower events including vanishing net charge.** Approximate the Jordan parts of any prescribed $\nu$ by positive and negative compact-core clusters at finitely many mutually separated centers, and supply the additional energy by the [neutral wave trial](massive_logarithmic_joint_profile.md). Use scale $s_N$ in the template multiplicities and neutral wave amplitude in place of the previously fixed integer charge. In the unconditioned theory the two signed counts can be rounded independently. In the conditioned theory at total $x$, rounding produces a net discrepancy $o(s_N)$ from $q_N$. Add enough cores of the required sign to obtain exactly $q_N$, which changes both weak targets and the action divided by $s_N$ by $o(1)$. To cover uniformly every size of such a correction, including $\nu=0$, first add one small positive atom and one equally weighted negative atom, each of fixed mass $\eta>0$ in units of $s_N$, at distinct centers disjoint from the specified supports. These auxiliary clusters fit in every fixed weak neighborhood for sufficiently small $\eta$; one can choose their positions distinct from all finitely many other atomic and wave centers. Both sign counts now tend to infinity, have opposite signs of charge on their pure reference fields, and can absorb all integer rounding corrections by adding to one of these clusters. The incurred excess action and signed low-mode mass cost in the scaled logarithm is at most $2\eta(8\pi^2+2\alpha)$ after the template tolerance tends to zero. The two sign references still have small relative excess and the mixed three-field count bound of the joint proof applies. Every core count is $O(s_N)=o(V)$; the physical cluster diameters shrink, the $cg_N$ Haar cubes remain in the specified weak neighborhoods, and $g_N\sqrt V=o(\sqrt{s_N})$ controls the energy errors. Sending first the template tolerance and then $\eta$ to zero yields the open-set lower $-J$ with the common Haar division, also at every prescribed exact $q_N$.

For the exact-charge denominator, the same upper with the constant sign test and the Hodge inequality gives rate no larger than $-(8\pi^2+2\alpha)|x|$. The lower just proved applied to any measure of constant sign and total $x$ with $\mu=8\pi^2|\nu|$ gives equality; it applies at $x=0$ for all prescribed $q_N=o(s_N)$ by the auxiliary pair construction. Division thus gives the conditional rate in the statement. All claimed rates are good by weak compactness at bounded total variation on the fixed torus and lower semicontinuity of the variation norm. For the unconditioned signed marginal the rate is $(8\pi^2+2\alpha)\|\nu\|_{\rm TV}$, and its further contraction to total charge gives $(8\pi^2+2\alpha)|x|$.

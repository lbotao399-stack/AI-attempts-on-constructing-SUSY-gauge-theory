# Before selection, two laws at zero gauge parameter

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· U1.U05, U1.U10 and U1.U18 · adjoint overlap

## What is eliminated

[FromMoments.family](SectorGap/DiskFamily.lean) identifies
`FromMoments.Inputs u l K C` with the original
`Energy.FamilyEstimates u.disk l K C` when $C>0$, using the
existing finite-volume holomorphy and flux nonnegativity results.
The [application](SectorGap/Application.lean) uses the same interval,
cutoff and period choices, the same normalized vacuum lower bound and
the same remaining fitted programme with the [equivalent signed pair test](short-moments.md). It calls `conditional` with
`u.disk` and the proved `u.formulas`. No user-supplied continued
partition function, ratio derivative or limiting family occurs in
the replacement tests.

The data `u : PhysicalSector.Bare fam` still prescribe the actual
trajectory, disk, bare coupling $\beta$ and analytic common subtraction
$W$. Each test at a fixed box, cutoff, coupling and precision uses
finitely many real action moments under the two original laws with
**gauge parameter zero** and gluino mass zero. The required orders
can grow. The bounds over the disk, periods and cutoffs are open,
as are the subsequent interacting source estimates. An equivalence
does not prove either side of it.

## The two exact laws

Write $g=(\mathrm{fam.tr}\ \mathrm{fam.lo}).\mathrm{lattice}(i,N)$.
Its side in sites is $n$. The common physical volume is $V=L_i^4>0$.
The original regulator uses exactly the same number of sites for all
couplings. With product Haar measure $dH$, let $w_A$ be the real
part of the ordinary zero-coupling gauge density times the original
massless vacuum, and $w_P$ the real part of the magnetic density times
the massless Berezin reading at the identity. The gauge factors include
their collars. The U02 ordinary density and `PhysicalSector.magnetic_density`
give nonnegativity and zero imaginary parts pointwise.
The real moments below are *unnormalized* and include $j=0$.

For each law use its own plaquettes in
$S=\sum_{x,\mu<\nu}\operatorname{Re}\operatorname{Tr}U_{\mu\nu}(x)/2$.
The magnetic sum evaluates the lifted plaquettes at embedded base
sites. Put $M=6n^4$, $r=M/57600$, $c=M-r$, $Y=S-c$.
[DiskGauge](SectorGap/DiskGauge.lean) proves $|Y|\le r$ on the
support in the pointwise sense $w\ne0$. It uses the original
admission inequality for A and the
[magnetic support argument](short-moments.md) for P.
For **every complex** $\beta,W$ write $a=\exp(-W+\beta c)$. The
exact subtracted integral in either sector is
$$
 F=e^{-W}Z(\beta)=a\int e^{\beta Y}w\,dH .
$$
The pointwise factorization precedes integration. Taking real parts
of the continued integrand here would lose the phase on the disk.

## Deterministic precision, including amplification

At absolute precision $\epsilon>0$ set
$$
 \mu_j=\int Y^j w\,dH,\qquad
 m=\left\lceil e|\beta|r+
      \log(1+|a|\mu_0/\epsilon)\right\rceil,\qquad
 T(\epsilon)=a\sum_{j<m}\frac{\beta^j}{j!}\mu_j .
$$
The [complex Taylor tail](SectorGap/DiskTail.lean) is bounded by
the real tail at $|\beta|r$. Tilting its nonnegative terms by
$\exp(j-m)$ bounds it by $\exp(e|\beta|r-m)$. Consequently
$$
 |F-T(\epsilon)|\le |a|\mu_0\exp(e|\beta|r-m)\le\epsilon .
$$
[DiskMoment](SectorGap/DiskMoment.lean) proves the integral identity
for the finite sum, integrability and this estimate even if
$\mu_0=0$. The common prefactor has to enter the order before the
comparison. For example at $\beta Y=1$, unit reference mass and
$\epsilon=1$, using $|a|=1$ to choose the order gives $m=4$.
With the actual $|a|=1024$ the error is $1024(e-8/3)>1$.

## Replacing three absolute estimates

With $T_A,T_P$ at the specified coupling, the tests in
[DiskCosts](SectorGap/DiskCosts.lean) have the following quantifiers.

| Test | Requirement | Conversion |
|---|---|---|
| `Bound` | A single $M_0$ bounds both $|T_A(V)|,|T_P(V)|$ by $e^{M_0 V}$ throughout the disk, for all $i,N$. | In either direction enlarge $M_0$ to $\max(M_0,0)+1$. This absorbs an additive $V$ even for $V<1$. |
| `Anchor` | One $A$ works for all $i,N$. Some real $|y|\le R/8$ in each box has $|T_A(\delta_A)|\ge e^{-AV}$, where $\delta_A=e^{-AV}-e^{-(A+1)V}$. | Pass to $A+1$ in either direction. The next error is $e^{-V}\delta_A\le\delta_A$. |
| `Small` | For every $i<lK$ and each coupling in the closed real interval there is a $b>0$ with $\operatorname{Re}T_P(b/2)\ge b$ eventually in $N$. | Halve the proposed lower bound in either direction. The cutoff threshold can depend on the period and coupling. |

The holomorphic bare-coupling rate and the two real shift inequalities
are unchanged. The first bound controls the summed complex polynomial,
so it permits cancellations. There is no claim that the triangle
inequality on its individual terms gives an adequate physical price.

## Replacing the twist and energy readings

Use the existing grid of $N+1$ cells on $[\ell,r_*]$ with width
$h_N=(r_*-\ell)/(N+1)$. In a cell $x,y=x+h_N$ replace both
partition values at both ends by $T(h_N^2)$ and take their real
parts. The bare-coupling chord is exact. The resulting chord error
for each sector is at most $2h_N$. A mere $O(h_N)$ error on the two
values can leave a nonzero chord error of 2 even for a constant function.

More explicitly, writing $A,P$ for the left-end values and
$\Delta$ for the divided difference, the fourth coordinate is
$$
 Z=-\frac{3}{4\pi^2 V}\,
   \frac{(\Delta P)A-P(\Delta A)}{\Delta\operatorname{Re}\beta}.
$$
The bare rate of the prescribed family bounds the denominator away
from zero. There is **no division by an approximate $A$ or $P$**.
The two statistics are $P-A$ and the original continuous weighted
residual
$$
 (x-\ell)(r_*-x)AP\left(s Z A^{\eta/V}-C AP\right).
$$
The latter uses the Lean real-power convention on the entire real
axis. A negative approximation near a zero is permitted. Only the
exact limiting readings are used for positivity and recovery of
the logarithmic derivative.

[DiskMesh](SectorGap/DiskMesh.lean) takes any sequence of cells on
an increasing cutoff sequence. First select a limiting location,
including the endpoints. Then take the simultaneous normal-family
subsequence for the exact functions and the bare derivative. The
exact left-end readings and chords converge by the existing moving
point and chord lemmas. The two deterministic errors above prove
the same limits for their polynomial approximations. This works
even when their degrees jump, with no differentiability assumption
on $T$. On this common subsequence both statistics have the same
limits as their exact counterparts. Applying `from_cells` and
`VanishesAbove.limit` in the two directions gives the original
uniform upper-error test at each fixed period.

`Checks` retains both signs $s=1,-1$ at each $\eta>0$ with a
constant chosen before the period. At $\eta=1,s=-1$ it also
retains every positive tolerance eventually in the period.
This is exactly the order required in [GridEnergy](SectorGap/GridEnergy.lean).
The independent [rational tests](check_disk.py) cover nontrivial
phases, zero weight, negative coupling, common amplification and
changing orders. See [reproduction](replay.md).

Li Botao, operator. OpenAI Codex GPT-6, AI author.
31 December 2026 UTC. Independent scientific review pending.

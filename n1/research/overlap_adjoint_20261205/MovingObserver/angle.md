# A kinetic bound on the whole kernel of the native moving observer

Use $E,h$ of [Concentration](concentration.md) and
$t,R,\chi,\gamma,\delta,\mathcal A,\mathcal G$ of
[History](history.md). All norms are counting norms.
Use the genuine uncut column $B_{t,N}$ on that history with
every wave factor. For the proof write
$$
 B_{t,N}=R^{3/2}\exp\left(\frac12
     \sum_{\substack{t\le j<N\\\mathrm{steps}}}z_j\right)\bar B ,
 \qquad
 Q_t=(B_{t,N}B_{t,N}^\dagger)^{+1/2} B_{t,N},
 \qquad P_t=Q_t^\dagger Q_t .
$$
Here $z_j$ is the wave of [Interval §1](../overlap_window_interval_dec28.md)
and $+1/2$ on the Gram denotes the positive square root of its
Moore–Penrose inverse. The scalar in front of $\bar B$ is the
literal one from [Bands §1](../overlap_schedule_bands_dec26.md).
No wave is removed from a physical reading.

## 1. Energy and path weights

Let $G(v)^2$ be the sum over positive fine edges of the squared
covariant differences, with the four spin signs. By
[Plaquette (2)–(3)](../plaquette_low_mode_count.md),
$$
 G(v)^2\le28\|Dv\|^2+
          2\sum_{\substack{x\\\mathrm{sites}}} W(x)\|v(x)\|^2 .
$$
The proof uses only the unitary shifts, reversal and cancellation
of seam signs around each plaquette. Thus it applies to the four
flat antiperiodic transitions. The multiplication $W$ is thirty
times the maximum nearby adjoint face chord. It is at most
$1/2$ on the admitted support and at most $60\delta_0$ outside
$\mathcal A$ by the four-bond enlargement and
$\|1-\operatorname{Ad}U_p\|\le2r_p$. Hence on $\mathcal G$,
$$
      G(v)^2\le (28h^2+120 y^{-\chi}+a^{1/256}
                          +C_{J,L}y^{-6\chi+4\gamma})\|v\|^2
                                 \quad(v=Ev).                       \tag{1}
$$

For a root $i$, let $w_{i,z,\pi}$ be the probability weight
of a path record $\pi$ from a fine site $z$, and $U_\pi$ its
unitary transport into the output frame, seam signs included.
Use every choice in the given substitution. By Bands §4 each
step has row mass one and column mass $L^{-4}$ after the
scalar is displayed. The first centered digit is uniform
modulo $L$, and convolution with the remaining $J-2$ digits
preserves this. Composing on the actual shared history gives
$$
 \begin{aligned}
 (\bar B v)(i)&=\sum_{\substack{z,\pi\\\mathrm{paths}}}
                                  w_{i,z,\pi} U_\pi v(z),\\
 \sum_{\substack{z,\pi\\\mathrm{paths}}}w_{i,z,\pi}&=1,\qquad
 \sum_{\substack{i,\pi\\\mathrm{roots,\ paths}}}w_{i,z,\pi}=R^{-4}.
 \end{aligned}                                                     \tag{2}
$$
These equalities also hold at irregular roots. In particular
$\sum_\pi w_{i,z,\pi}\le R^{-4}$ with the sum over paths at
fixed endpoints. Jensen gives $\|R^2\bar B\|\le1$.

## 2. The entire norm deficit

For each $i$, write $V_i$ for the weighted variance of the
vectors $U_\pi v(z)$ about $(\bar B v)(i)$ in (2).
Then
$$
              \|v\|^2-\|R^2\bar B v\|^2
                       =R^4\sum_{\substack{i\\\mathrm{roots}}}V_i .
                                                                   \tag{3}
$$
The part from irregular roots costs at most
$\|\mathbf1_\mathcal A v\|^2$, by (2) and the inclusion of
all their input sites. We estimate the variance at the remaining
roots using the [direct path argument](../../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/U13/U13-actual-moving-observer-direct-covariant-weighted-Poincare-improvement-dec30.md).

Let $C_i$ be the $R^4$ disjoint fine children of $i$.
For $x\in C_i$ use the direct coordinate path from the root
to $x$, in transport order, to bring the output frame to $x$.
The variance is no greater than the mean squared difference
from $v(x)$ in that frame. Average this inequality over $x$.
At a regular root replace intermediate coarse edges by the
straight finer paths of [History §1](history.md).
At successive levels there are at most $C_J L^j$ edges to
replace after $j$ refinements, by summing the geometric
sequence of lengths from the original step paths.
By telescoping unitary products the accumulated error is
at most $C_{J,L}R\delta$. The entire fine path has length
at most $C_{J,L} R$. Sort the concatenated path to the fixed
coordinate-order path from $z$ to $x$ by at most $C_{J,L}R^2$
adjacent exchanges and exact cancellations. On the lift each
exchange costs at most $2\delta$ in the adjoint norm.
All tests of the enlarged hull apply. The spin transitions
telescope with the original endpoint signs. Denote the direct
transport by $U_{x,z}$. The variance contribution from regular
roots is at most
$$
 2\sum_{\substack{i\ \mathrm{regular},\ x\in C_i,\ z,\pi\\
                       \mathrm{children,\ paths}}}
            w_{i,z,\pi}\|v(x)-U_{x,z}v(z)\|^2
              + C_{J,L}R^4\delta^2\|v\|^2 .                        \tag{4}
$$
The averaging over $x$ has canceled $R^4$ in (3).
For the error use (2) after the sum over the $R^4$ children.

For each direct path telescope the signed covariant differences
and apply Cauchy–Schwarz with its length, at most $C_{J,L}R$.
A fixed positive edge, counting both directions of traversal,
can occur for at most $C_{J,L}R^5$ endpoint pairs. On the
three transverse coordinates either $x$ or $z$ is fixed
according to the coordinate order, and the two longitudinal
coordinates have at most $C_{J,L}R^2$ choices. All sites lie
within $C_{J,L}R$ of the edge and $x$ specifies its root.
The weight summed at each pair is at most $R^{-4}$.
The first term of (4) is therefore at most $C_{J,L}R^2G(v)^2$.

Combining (1)–(4) and History (3) gives, on $\mathcal G$,
$$
 \begin{aligned}
 \|v\|^2-\|R^2\bar Bv\|^2
 &\le \|\mathbf1_\mathcal A v\|^2+
       C_{J,L}\left(R^2G(v)^2+R^4\delta^2\|v\|^2\right)\\
 &\le C_{J,L,d}\,y^{-7\chi/8}\|v\|^2,\qquad v=Ev .
 \end{aligned}                                                     \tag{5}
$$
Indeed $4\gamma=\chi/8$, $\delta^2=y^{-\chi}$ and $h$ and
$a^{1/256}$ decrease faster than every inverse power of $y$.
This estimate is simultaneous on the whole low space, including
the kernel of $D$ and arbitrary ties.

## 3. The uncut output Gram and the true high complement

Before any spectral restriction, the polar identity gives
$$
 B_{t,N}=(B_{t,N}B_{t,N}^\dagger)^{1/2}Q_t,\quad
 P_t^2=P_t=P_t^\dagger,\quad B_{t,N}P_t=B_{t,N}.
$$
Indeed the eigenvectors of the Gram with eigenvalue zero are
killed by $B_{t,N}^\dagger$ and the positive ones give an
orthonormal input frame after division by the square roots.
For $v=Ev$ use (5) on $v$. By the global contraction (2),
$\|R^2\bar Bv\|=\|R^2\bar BP_tv\|\le\|P_tv\|$.
With $\varepsilon=y^{-\chi/2}$, after increasing the onset,
$$
   (1-\varepsilon)E
     \ \le\ E(R^2\bar B)^\dagger(R^2\bar B)E
     \ \le\ E P_t E\ \le\ E.                                     \tag{6}
$$
Thus the actual unnormalized Gram on inputs restricted to $E$
has the first two bounds multiplied by
$R^{-1}\exp(\sum_{t\le j<N,\ \mathrm{steps}}z_j)$.
This keeps even the small physical scalar. On outputs,
$B_{t,N}E B_{t,N}^\dagger$ has the same positive eigenvalues,
and no positivity is asserted on its nullspace.

Now $\|E(1-P_t)\|^2=\|E(1-P_t)E\|\le\varepsilon$. In particular
for **every** $v\in\ker B_{t,N}=\ker Q_t$,
$$
 \boxed{\displaystyle
 \|Dv\|^2\ge h^2\|(1-E)v\|^2
       \ge (1-\varepsilon)a^{2-1/256}\|v\|^2 .}                    \tag{7}
$$
The physical squared floor $(1-\varepsilon)a^{-1/256}$
diverges. This proves the actual
[HiddenGap](../../mass_gap_physical_observer_and_spectral_boundary_20261229/XuGap/Sprint07ActualWindow.lean)
implication at **every** lower cutoff and every fixed physical
upper threshold eventually, on $\mathcal G$. There is no
prior support condition on $v$, nor any assumption that $P_t$
commutes with $D^\dagger D$. The upper bound on the output
dimension as a fraction of the fine dimension is exactly
$R^{-4}$ before possible rank loss, at most $y^{-3\gamma}$
after the common onset. It still allows a divergent rank.

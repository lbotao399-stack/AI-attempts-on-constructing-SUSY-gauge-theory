# A thermal winding with Haar angle under the complete terminal overlap law

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **0bdbb17b2f2852ab1e1d8b6226268bb7ba6fa6fe**,
ledger **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**.

## 1. The physical law and the choice of curve

Take $N=32b$, $b=3^i$, $V=N^4$, and $\beta/\log N$ in a fixed
compact positive interval. Use periodic gauge links and spatial spin,
antiperiodic time spin, the [original smooth gauge product](gauge_weight.md)
**b48862a87ad76d1e70707bb647f582671a73238f** and one positive
Majorana exponent in the untwisted prescription. Use the
[November half overlap, polar_square, polar_star and gw](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
**87963f7dd352d0ef4ef29b075298251b2d95ad86**. The Hermitian
Wilson kernel $H$ satisfies $H^2\ge1/2$ on this support, so the
polarity is a self-adjoint involution. With chirality $\Gamma$,
$D=(1+\Gamma\operatorname{sign}H)/2$ is a contraction and
$D+D^\dagger=2D^\dagger D$. These statements permit zeros of $D$.

Write $d\mu_\beta$ for the gauge weight times product Haar,
$\mathbb P_{\rm g}$ for its normalization, and $Z_0$ for the
integral of the original vacuum Pfaffian against $d\mu_\beta$.
Use the [complete terminal top](terminal_normalization_equivalence.md)
**ef6705e3d242dbf45e254e813260a56b1f1575b1** at one fixed grid,
$r=12\cdot32^4$, $Q_b$ its original transported coisometry,
$c_b=(1-b^{-1})/2$. With the original Majorana charge matrix $C$,
$$
 T_b=c_b^{r/2}\operatorname{Pf}\!\left(
      C[D+(b c_b)^{-1}Q_b^T Q_b]\right),\qquad
 d\mathbb P_b^{\rm top}
       =T_b\,d\mu_\beta\Big/\int T_b\,d\mu_\beta .                   \tag{1}
$$
No average over the grid or the charged sectors is taken in (1).
All expectations below without another measure specified use (1).
In particular the endpoint operator and every source path in $Q_b$
stay unchanged.

Let $\ell=1+\log\beta$ and $s=\ell^{33}\beta^{-3/2}$. Here and below
take $N$ sufficiently large. The following auxiliary counting law
chooses a **curve**, independently of all gauge and fermion data:

* Choose its spatial site uniformly. Start at time zero and go
  once around the positive time direction.
* At each even time, independently with probability
  $p=\beta\ell^2/N$, replace just that forward link by one of
  its six three-link staples with equal probabilities. A staple
  goes one spatial step, one time step and one spatial step back.
  Odd time steps stay straight.

Write $\omega$ for this choice, $\mathbb E_\omega$ for its average,
$P_\omega(U)$ for the ordered fundamental product. It winds once,
stays within one spatial lattice step of the line, and has no
repeated link. It agrees with the original straight winding on
every flat field. Its length exceeds $N+2\beta\ell^2$ with probability
at most $e^{-c\beta\ell^2}$ by the binomial bound. Let
$\phi_\omega=\arccos(\operatorname{Tr}P_\omega/2)\in[0,\pi]$
and use the folded thermal angle
$\Theta_\omega=|\pi-2\phi_\omega|$. The fold identifies the
two center lifts, which have the same adjoint spectrum.

For any fixed choice at each cutoff of a measurable scalar
$0\le F_N(U)\le1$, independent of $\omega$, we prove
$$
 \boxed{\displaystyle
 \mathbb E_\omega\sup_{I\subset[0,\pi]\ {\rm intervals}}
 \left|\mathbb E[F_N\mathbf1_{\{\Theta_\omega\in I\}}]
       -\mathbb E F_N\int_I\frac{1+\cos\theta}{\pi}\,d\theta\right|
                       \le C s^{1/6}.}                              \tag{2}
$$
The constant is uniform in the statistic. The supremum over
statistics is **outside** the path average. For each prescribed
countable list of such sequences, almost every sequence of curves
obeys convergence to zero simultaneously for that list. In
particular one can fix a deterministic curve at each cutoff.
The gauge integrations for a fixed curve have no new variables.
This is a winding observable on the original fine links. It does
not imply the result for the undeformed straight product or for a
prescribed product of the retained terminal links.

## 2. Two independent physical fields

We use the second moment of the density relative to pure gauge
only as a comparison for rare events. By
[corner pressure (1)](overlap_corner_pressure_dec19.md)
**c803fd944a22911d4191ad468db5e5b9b25425d4**
and [translated tails §2](overlap_path_law_dec20.md)
**698dcb137b2e6f448a3fdbe443518aade689e764**,
$$
 \log \mathbb E_{\rm g}
       \left(\frac{d\mathbb P_b^{\rm top}}{d\mathbb P_{\rm g}}\right)^2
                     \le C V s .                                    \tag{3}
$$
Indeed the shifted singular list, in decreasing order after its
first $r$ slots, is bounded by the list of $D$ shifted by $r$ by
min–max. The first $r$ slots are bounded by $1+(bc_b)^{-1}$.
In the remaining half product raise every singular value below
$\beta^{-1}$ to that floor and restore the missing slots at cost
$\beta^{r/2}$. This gives the clipped product $C_0(\beta^{-1})$
of corner pressure. The denominator in (1) is at least
$c_b^{r/2}Z_0$ by positivity of the paired insertion coefficients.
Use corner pressure at $m=0$ and power two, absorbing
$O_r(1+\log\beta)$ into $C V s$. In particular no inverse of a
massless Pfaffian is needed at any field.

Take two independent fields $U,U'$ with law (1). A pure product
event of probability $\le e^{-B V s}$ costs at most
$\exp(C V s-B V s/2)$ under this pair by Cauchy–Schwarz.
In either field, except with probability $e^{-cVs}$, the number
of elementary faces with fundamental chord $|1-U_f|>\ell/\sqrt\beta$
is at most $C V s/\ell^2$. Here chord means operator norm.
Apply translated tails (2)–(3) at side one, threshold $\ell^2$,
for every orientation. The term $e^{-c\ell^2}$ is eventually
smaller than $s$. This count includes the six faces incident
to any chosen link, with a bounded multiplicity when counted
over the lattice.

## 3. Six local rotations in the two fields

At a temporal link $e$ denote the six staple products by $S_j$,
$j=1,\ldots,6$. In $SU(2)\times SU(2)$ take
$$
       g_j=(S_j U_e^{-1},S'_j (U'_e)^{-1}),\qquad z_j=\log g_j .
$$
Use principal logarithms near identity in the orthonormal
coordinates $\mathrm i\sigma_i$ of the unit three-sphere, with
the Pauli matrices $\sigma_i$ on each factor. Call the link good
if the six relative products have both chords at most
$\ell/\sqrt\beta$, all faces incident to the six alternative
temporal links obey the same chord bound in both fields, and
$$
       \sigma_{\min}[z_1,\ldots,z_6]\ge\kappa/\sqrt\beta              \tag{4}
$$
as a real six by six matrix, for a sufficiently small absolute
$\kappa>0$. The test is invariant under separate root rotations.

With probability at least $1-e^{-c V s}$, all but $C s N^3$
spatial lines have at least $N/4$ good even times. To prove it
first count the failures of any chord requirement in the pair by
§2. A face appears in a bounded number of tests, so these account
for at most $C V s/\ell^2$ link tests. We bound the remaining
failures directly at the level of whole lines.

Fix one spatial line or a set of spatial lines at pairwise graph
distances greater than four, and any specified even times on them.
Under the pure probabilities condition on all links except the
six alternative time links per test in each copy. These free
variables are distinct and no plaquette contains two of them:
two temporal bonds in one plaquette are spatial neighbors at the
same time, whereas the six neighbors of one site are pairwise
at graph distance two. No straight time link of a test is free.
Thus the conditional variables are independent. Each staple depends
on its own free link by fixed left and right translations.

At any test for which the chord requirements are possible, the
six staple centers of each free variable all lie within
$\ell/\sqrt\beta$ of some common point. For $SU(2)$ identified with
the unit sphere in $\mathbb R^4$, their sum has length between
three and six eventually. Let $v_0$ be its unit direction. The
conditional Wilson factor divided by its maximum is exactly
$\exp(-\beta|\sum v_i|\,|v-v_0|^2/2)$ for centers $v_i$, where
the sum is over the six incident faces. The convolution collars
are bounded above everywhere and below by a fixed positive
constant on $|v-v_0|\le\beta^{-1/2}$ eventually, by continuity
and their positive value at identity. Consequently the conditional
density against Haar is at most
$$
                  C\beta^{3/2}e^{-c\beta |v-v_0|^2}.                 \tag{5}
$$
If no such common point exists, the event requiring those chords
is empty. Every center here is fixed by the conditioning.

On the chord test, each relative product is in a fixed small
logarithm chart. Its peak direction after the two translations
also lies in that chart since a realizing variable is within
$C\ell/\sqrt\beta$ of the peak direction. The chart is uniformly
bi-Lipschitz there with bounded Haar Jacobian. Thus, with the
chord restriction, the conditional density of any
$\sqrt\beta\,z_j$ is bounded by $C e^{-c|z-z_0|^2}$ in its six
real coordinates $z$, with some center $z_0$. This bound is
for the restricted **subprobability**. No division by the
probability of passing a test occurs.

If (4) fails, a unit vector of coefficients gives a combination
of the scaled columns of norm $<\kappa$. One coefficient has
modulus at least $1/\sqrt6$, so that column is within
$\sqrt6\,\kappa$ of the span of the other five. Conditional on
the other columns, integrate (5) over that slab, using any
one unit normal to the span. This costs at most $C\kappa$ uniformly
in the center. Sum over the six choices. By independence across
tests, the pure probability that $j$ prescribed tests pass the
chord conditions but fail (4) is at most $(C\kappa)^j$.

If more than $D s N^3$ lines have fewer than $N/4$ good even
times, first discard lines with at least $N/8$ chord failures.
Their number is at most $C s N^3/\ell^2$ on the event in §2.
Greedy selection then leaves at least $cD s N^3$ mutually
separated lines, each with at least $N/8$ failures of (4)
passing all chords. Use just $\lfloor cD s N^3\rfloor$ such
lines. Summing the subsets costs at most $2^{N^3}$ for the
lines and $2^{N/2}$ per selected line for the times. Choose
$\kappa$ small so the cost per selected line including its
failures is at most $e^{-c'N}$. Since $N^3=o(Vs)$, the pure
probability is at most $e^{-c''D V s}$ eventually. Take $D$
large enough for (3), proving the asserted line count.

## 4. From two fields to one fixed observable

Write $R_k$ for the unitary $SU(2)$ representation on the symmetric
$k$th power of the fundamental plane and $\chi_k$ for its trace.
Take $1\le k\le c_0\sqrt\beta/\ell$ and use
$R=R_k\otimes\overline{R_k}$ on the two separate group factors.
At a good link, the expectation of the pair of representation
matrices at that step is
$$
             M R(U_e,U'_e),\qquad
       M=(1-p)1+\frac p6\sum_{j\ {\rm staples}}R(g_j).
$$
In the variance of these unitary images of a unit vector $v$,
retain just the pairs containing the straight choice. Then
$$
 \begin{aligned}
  1-\|Mv\|^2
     &\ge\frac{(1-p)p}6
           \sum_{j\ {\rm staples}}\|(R(g_j)-1)v\|^2\\
     &\ge c p\sum_{j\ {\rm staples}}\|dR(z_j)v\|^2
       \ge c p\,\frac{\kappa^2}{\beta}\,2k(k+2).                    \tag{6}
 \end{aligned}
$$
Here $dR$ is the Lie algebra action. The first-order comparison
is an inequality on the imaginary eigenvalues of the skew generator:
their moduli are at most $C k\ell/\sqrt\beta\le\pi$ by choosing
$c_0$ sufficiently small, and $|e^{\mathrm i t}-1|\ge2|t|/\pi$
on that interval. The last inequality is (4) applied to the
linear map $z\mapsto dR(z)v$ and the sum of two Casimirs. In the
metric of §3, the negative sum of the three generator squares on
one symmetric power is $k(k+2)1$: it is scalar by invariance and
its normalized trace is three times the mean of the squared
weights $k,k-2,\ldots,-k$. Both copies contribute, even though
the **same** staple choices are used in them.

For all other time steps the mean is a contraction. Conditional
on the two fields and the spatial site the choices at distinct
times are independent, so their mean matrices multiply in the
actual path order. On a line with $N/4$ good times the product
norm is at most $\exp(-c k(k+2)\ell^2)$ by (6). Taking the trace
on the two factors, using §3 and averaging the spatial site gives,
for any complex statistic $|F_N|\le1$ independent of the path,
$$
 \boxed{\displaystyle
 \mathbb E_\omega
       |\mathbb E[F_N\chi_k(P_\omega)]|^2
    \le C(k+1)^2\left(s+e^{-c k(k+2)\ell^2}\right).}                \tag{7}
$$
Indeed the square uses independent $U,U'$ with factors
$F_N(U)\overline{F_N(U')}$. Their moduli are bounded by one.
This is the reason for testing all six directions in *two*
copies in §3. An averaged first moment over paths would not
give (7).

## 5. The interval bound

Haar class angle has density $2\sin^2\phi/\pi$ on $[0,\pi]$.
The two inverse branches of $\theta=|\pi-2\phi|$ give
$(1+\cos\theta)/\pi$. For $0\le F_N\le1$ extend the class
angle measure of mass $\mathbb E F_N$ evenly to the full circle
by averaging $\phi$ and $-\phi$, and do the same for Haar times
that mass. Let $\Delta_k$ be the difference of their Fourier
coefficients at integer frequency $k$. By
$2\cos(k\phi)=\chi_k-\chi_{k-2}$ with $\chi_{-1}=0$,
cancelling the constant terms and using (7),
$$
           \mathbb E_\omega|\Delta_k|\le C(k+1)\sqrt s
             \quad (1\le k\le c_0\sqrt\beta/\ell).
$$
Haar has zero mean for every nontrivial character.

For clarity, convolve an interval enlarged by $h$ on each
side with the Fejér kernel of order $L$, of mass one on the
circle. Its mass outside distance $h$ is at most $C/(Lh)$ by
the squared sine formula. Adding this constant gives a majorant
of the original interval. Use the complement for the other
bound, with endpoint choices covered by the same enlargement.
The reference density is bounded, and the nonzero Fourier
coefficients of the enlarged interval cost at most $C/k$.
The mass error is therefore at most
$$
 C\left(h+\frac1{Lh}
      +\sum_{1\le k\le L\ {\rm frequencies}}\frac{|\Delta_k|}{k}
                                                        \right).
$$
A folded interval uses a bounded number of circle intervals.
Take $L=\lfloor s^{-1/3}\rfloor$, $h=L^{-1/2}$. This $L$ is
within the range of (7), and path averaging gives (2).

For fixed $k$ the right side of (7) is summable over $i$ since
$\beta$ grows linearly in $i$ and $s=\ell^{33}\beta^{-3/2}$.
Thus almost surely the coefficient differences tend to zero
for all fixed $k$ and all members of any prescribed countable
list. First take the cutoff limit at fixed Fejér order and then
let the order tend to infinity. The length exceptions are also
summable. This proves the deterministic-sequence conclusion.
It does not select paths using a sampled configuration.

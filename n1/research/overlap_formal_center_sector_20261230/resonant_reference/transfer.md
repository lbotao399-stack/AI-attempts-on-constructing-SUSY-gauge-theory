# What propagates to larger periods

All conclusions here are conditional on the [inputs](README.md).
The original Winding and Marked results explicitly restrict their
conclusions to 28 nontrivial twists. This note gives the changes
for the seven cuts. Winding/comparison 423–447 and W/normalization
(N2) use an invertible physical plus map at the flat reference.
That argument fails on the cuts. We use [equation (16)](difference.md)
in its place.

## 1. Unmarked comparison up to the absolute estimates

Under the original component and chart estimates in Winding/README
107–157 and their stated compatibility conditions, the following
is the dependency check for applying the proof of Winding/comparison
through line 421.

* On these cuts the deck matrices are $I,J_c$ with central
  commutator. They are the choice $u=v_{\rm cut}$,
  $v=\mathbf1-v_{\rm cut}$ in Winding's notation. Thus local
  color changes extend by conjugation exactly as there. The two
  lift orders differ by a central sign. The pullback in
  Winding/repair 104–145 uses a **single** ordered group lift,
  including its frames. All relative frame signs on changing
  the group lift twice cancel on the group. The long-group
  correction and its compulsory seed product use only distances,
  coverage, and gauge-invariant face failures, all unchanged.
  No change is made to A's original ordered net. Inactive sites
  have no repair-frame dependence, in particular on the all-good
  fields in (10). Full-period curvature data keep their signs
  and their full radii.
* The free inverses **inside** a step are the gauge precision
  and the two augmented occupied Gram matrices. The gauge
  precision uses the local channel and tree coercivity on Lie
  variables in Winding/charts §3. It has no fermion character.
  The gap for both occupied Grams holds also at zero momentum.
  In A/occupied_ends (3) the punctured graph solves for every
  nonprincipal alias. The remaining principal minus slot is
  recovered by the nonzero box coefficient $t_0$, with
  $|t_0|\ge c L^{-1/2}$. The resulting inverse bound $CL$
  holds as $p\to0$. In the fixed spaces the projections
  extend continuously by bands (4). Their rank sum is constant,
  so both nonzero Gram gaps persist by continuity, using the
  identity completion of the second in curvature (4).
  Thus no inverse at the pole of $X$ is required. The
  contour estimates curvature (5)–(6) and the separate wave
  disk apply on the same common strip. Periodizing a summable
  lifted row on the periodic character gives the same absolute
  bound as on a shifted mesh. The image estimate for the
  free scalar in Winding/generated 176–194 is unchanged since
  $|\chi(k)|=1$ even for the trivial character. This is a
  calculation on the augmented Gram, never on $\log z_0$.
* In Winding/charts 136–150 the needed rank congruence is
  zero modulo four for the difference from the plus rank.
  The cut periods are rank two with $h=0$. Use A09 and the
  four-sign transfer on the bare corrected cap. Along a hybrid
  each corrected face belongs wholly to one endpoint. The band
  homotopy is used only on the reconstructed small cap, with
  its equal-displacement path estimates. No rank gap for
  compression to plus enters the projected changes.
* For the local cancellations and stability use the identical
  masks, Wilson history, zero-padded record convention, and
  integration at prescribed arguments in Winding/generated,
  charts and comparison §§1–4. Closed image terms use their
  reserved length before any summation. Open rows use their
  actual endpoint signs. All lifted absolute estimates and
  cancellation domains are unchanged by the extra unshifted
  mesh. In particular the kinetic readings at $q_f$ and
  the gauge readings at $q_g$ are taken **only on A**.
  The period matching of these tests on B is unnecessary.
  Keep the A subtractions of comparison 81–114,285–339, with
  residuals in the actual exponent on their complete supports.
  Losing a slot does not shorten a support. The tree and seed
  bounds and the input disk with fixed tests then have the
  same constants. This uses the original estimates before
  summing over physical support records.

For clarity, with $m_s=\lfloor n_s/(96b_s)\rfloor$, exponent-four
cover control of the unmatched output pays $2^{-2m_s}$ when
returned to exponent one. The common-input comparison uses the
short lifted A terms, with pre-existing long input errors at
their input reserve. The residual estimate has the form
$\epsilon_s\le C_* w_s 2^{-2m_s}+K_L\epsilon_{s+1}$ including
the corresponding bare startup bound. Since $m_{s+1}$
grows by at least a factor two, the large initial side choice
of comparison (9)–(10) gives $\epsilon_s\le2C_*w_s2^{-2m_s}$.
The A norm $w_s/1000$ and this difference yield $w_s/500$.
The regular log thus has (13) and no exceptional term survives
on our all-good cube. The absolute terminal estimate of
comparison §5 **through line 421** gives
$$
       |D^B_{i,J}(z)|\le e^{M_0 V_0}\quad (|z|<1),\qquad
       M_0=C_{L,h_*}(1+x).                                        \tag{18}
$$
The holomorphic family uses the fixed A numbers and barrier
tests. At real parameters the pair marginal after tag integration
is the pushforward of the nonnegative original Pfaffian times
the real normalized gauge likelihood. Pair preservation at fixed
coarse output with those likelihoods is needed for this assertion.
Equality of two global integrals alone would not justify (16).

This check identifies the dependence on the meshes in the earlier
proof. If the underlying component estimates or their use in the
projective charts have not been established for a chosen auxiliary
implementation, keep the pre-pairing inputs listed in README explicit.
The new first-period lemma works from those inputs directly.

## 2. The same trajectory gives a period-uniform maximum

Let $J_*=s_*+1$. A/division_periods §§1–2 with the four-sign
A hierarchy compares $(i,J)$ and $(i-k_0,J+1)$ whenever
$i\ge k_0$. These descriptions have the same dimensionless
microscopic lattice, faces and AP cuts. For real $|y|\le1/8$
in the second, the original **A** matching supplies $|t|\le1/4$
in the first with exactly equal bare coefficient and
$|u_0^A(i,J,t)-u_0^A(i-k_0,J+1,y)|\le\eta_0' V_0$.
The same B in the two descriptions therefore has the same
uncompensated integral. This is not a match of different
external classes. Hence
$$
 D^B_{i,J}(t)\ge e^{-\eta_0' V_0}D^B_{i-k_0,J+1}(y).
$$
The smaller period is at a *greater* depth, preserving $J\ge J_*$.

Here are the details reproducing the maximum argument with the
new onset. Put $\theta=1-\log4/\log7>L^{-4}$. Choose $A_1\ge A_0$
so $\theta(M_0+A_1)>M_0+\eta_0'+A_1/L^4$.
If the maximum on $[-1/8,1/8]$ were below $e^{-A_1V_0}$, apply
three lines to $D^B_{i,J}((e^\zeta+e^{-\zeta})/16)$ on the strip
$0\le\Re\zeta\le\log7$, whose image is in the disk. The left
boundary uses the assumed maximum and the right uses (18).
All real $|t|\le1/4$ are reached by $\Re\zeta\le\log4$.
Their bound $e^{[M_0-\theta(M_0+A_1)]V_0}$ contradicts the
comparison for a maximizing $y$ at the smaller period, by induction
from (16) with $V'_0=V_0/L^4$. Thus
$$
  \max_{|y|\le1/8,\ y\ {\rm real}} D^B_{i,J}(y)
      \ge e^{-A_1 V_0}\qquad(i\ge0,\ J\ge J_*).                    \tag{19}
$$
The maximum is a proof device. The physical trajectory is never
reset to its maximizer.

For each $(i,J)$ factor out the disk Blaschke factors for zeros
within radius $1/2$ of a real maximizer, using disk radius
$3/4$ there. Each factor at the center has modulus at most
$2/3$. By (18)–(19) there are at most
$m_d=\lceil(M_0+A_1)V_0/\log(3/2)\rceil$ such zeros with
multiplicity. The remaining analytic factor has modulus at most
$e^{M_0 V_0}$ by the maximum principle. Harnack on the radius
$1/2$ disk for its log deficit gives the factor three on radius
$1/4$. At real $0<t<1/8$ each removed factor is at least half
the distance from $t$ to the real part of its zero. Exclude
intervals of radius $J^{-1-\epsilon}$ about these real parts
for any fixed $\epsilon>0$. Their lengths sum over $J$ at
fixed $d$. Borel–Cantelli and countable intersection give for
almost every **single common** $t$ at each fixed side, eventually
in depth,
$$
 D^B_{i,J}(t)\ge
    e^{-3(M_0+A_1)V_0}(2J^{1+\epsilon})^{-m_d}.                   \tag{20}
$$
One can intersect with the same full-measure A restrictions and
those of the other 28 classes. For a specified displacement (19)
alone does not imply (20). Compactness on the common disk and
(19) also give a fixed-side positive bound eventually along a
common extracted subsequence outside the countable zero sets of
the limit functions, as in W/normalization after (N4).

## 3. Application to the marked estimates

This paragraph uses **additional** hypotheses, the transported
individual marked-step ingredients of Marked/README 136–184.
Use (18), (16), (19) here in place of (N1), (N2), (N3)
on the range $J\ge J_*$. This also applies to (M9). The gapped
physical comparison in division_small (3)–(4) is excluded.
No marked conclusion is used in (16)–(20). For the cut deck the
same fixed local frames and corrected leaves in Marked/local §1
apply to the two full sets of physical columns. The additional
Gaussian arguments are distinct physical coordinates. The
precision, windows and score estimates concern gauge channels,
unchanged by the periodic spin color. The slot proof of Marked/step
uses only the two augmented gaps, signed endpoint kernels and
the projected rank congruence in §1 above, with the stated
guards, variation and unmarked branch bounds. A local constant
gauge rotation on an injective lift still extends by deck
conjugation, so the one-slot covector still vanishes at zero.
None of the linear and connected estimates in (S1)–(S3) uses
the empty physical pairing as a pivot. Thus the same derivation
extends to the seven with **these** inputs. In particular this
requires no uniform lifted kinetic reading at zero external momentum.

For the exact complete words in README let $p=2k$.
Marked/multiscale (M7) bounds the weighted positive-degree
multiple-of-four coefficient sum, for each fixed subset, by
$$
 D_B(e^{s_0}-1)+e^{s_0}R_J^{-4}B_J .
$$
Here $D_B=D^B_{i,J}(t)$, $s_0=O(E d^4)$ from (M1),
$R_J=n_0L^{2J/5}$ and $B_J=O_{d,L,x}(E(3/4)^{J-1})$,
where $E$ is a fixed negative power of $1+x_J$ up to a constant.
At fixed side (20) absorbs the inverse scalar in the **second**
term after division. For the first it cancels exactly. Restoring
the two radii $1/(a Q(1+k))$ and $a/Q$ and summing subsets
therefore gives, at the same common targets and sufficiently
late depths,
$$
  I_{\sigma,k,q}\le\binom{n_\sigma}k
              (Q'pa)^p (Q' q/a^2)^q/q!,\quad
           Q'=Q^2,\quad Q=C(1+\beta)^C .                          \tag{21}
$$
Use $1+k\le2k$ for positive $k$, $q!\le q^q$, $0^0=1$.
The normalized empty coefficient is one, and $k+q$ odd
vanishes by charge. The polynomial is independent of the side,
but the onset can depend on it. With the uniform inputs in
Marked (M9) its slow window also follows by the same exclusion
argument, since (19) has constants uniform in $i,J$. There is
no unrestricted joint limit or equality of external weights.

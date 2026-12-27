# The six external center periods on the same fitted sequence

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D11.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November estimates of §§7–16 and 118–120 used
in the common schedule, in particular Proposition 118.6
and Lemma 118.7 on pp. 954–955, and the cited adjoint
inputs. Use the massless SU(2) adjoint Majorana overlap,
periodic fundamental links, antiperiodic spin in all four
directions, zero angle with trivial imposed center, all
saturated terms and the original single vacuum denominator.
Take the cutoff limit at fixed period before the selected
period limit at the same physical scale.

* [Spin declaration §§2–4](../../milestones/overlap_spin_1_12.md)
  **9e1dfdac39a5b1a1a4a06d1c171c24ad33790848**.
* [Selection §§1–2, (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Original trajectory §§1–4, (1)–(2)](overlap_antiperiodic_common_dec25.md)
  **7b906167516995dad0b39bbe0d74309ae5ea4eb4**.
* [Index, claim and §§3–5](nonabelian_center_index.md)
  **2d17682fdcb527df320e3797973cdd1b4a13802c**.
* [Surface §§1–3, (1)–(6)](overlap_joint_covariance_surface_dec27.md)
  **f75dc82d506de5a2e8860f9adef30cbbca1de9fe**.
* [Fixed limit §§1–5](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4, (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Inverse coupling (3)–(4)](overlap_occupied_running_dec24.md)
  **52565373e8e22a80c3396679b6485691534042a8**.
* [Running §§1–2 and 6, (3), (15)–(17)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [External anchors §§1–2, (1)–(2)](../overlap_d11_nonexact_center_flux_20261226/anchors.md)
  **e686669dd2444546b08c5de651ab5e9fe3053b64**.
* [External pressure (3), (12)](../overlap_d11_nonexact_center_flux_20261226/pressure.md)
  **81f4852fd2fdfbe0ec1c12950ea25e2e38d889e5**.
* [External sources §§1–3 and 5, (13)–(19)](../overlap_d11_nonexact_center_flux_20261226/sources.md)
  **dfe5aeeea49276fe93888dd2dfeebebd852e5d97**.
* [Signed split (S1)–(S3)](../overlap_d11_nonexact_center_flux_20261226/sheet/split.md)
  **12feb159d13e6623e021556f84e3eb5976f66eea**.
* [Integration review of 914](../overlap_d11_nonexact_center_flux_20261226/dot_integration_review_dec26.md)
  **abdcc493049572a25819d7a32b5c657b5dc24e08**.

The comparison uses the merged results of
[Issue 907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907),
operator Renko6626, OpenAI Codex, at the
blobs above. We keep their normalization.
Here we put their external readings on the
**ordered fitted selection** of the joint
hierarchy, with simultaneous fundamental
products and a marked odd kernel. The
vacuum used in Fixed limit and Volume
always has zero external periods.

## 1. Classification on the lift and on the torus

At depth $N$ the spacing is $a=a_N^1$ of
Selection and the number of sites on an
axis of the period $d$ is $d/a$, denoted
by $N$ instead in External anchors.
Keep the actual coupling
$\beta=\beta_{\rm bare}$ of Original
trajectory (1). For fixed $d=3^i$, $d/a$
is 32 times a power of three. By Inverse
coupling (4) with Running §2 for the
four signs,
$$
       \lim_{N\to\infty}\frac{\beta}{\log(d/a)}
          =\frac3{\pi^2}.                                          \tag{1}
$$
The additive $2\kappa$ in the fit is
retained. A fixed finite change of $d$
does not change this slope. Thus every
retained period has the required
logarithmic range after its own onset.

For a closed binary plaquette field $B$
let $b_{ij}$ be its sum modulo two on
a coordinate two-torus in directions
$i,j$. The sum is independent of the
other coordinates by summing closure
over the intervening prism. Representatives
are the intersections of the prescribed
pairs of outgoing wrap cuts, with the
other two coordinates arbitrary.
The cubical circle has one independent
class each in degrees zero and one.
Tensoring the four cochain complexes
over the binary field gives six
independent degree-two classes detected
by these six sums. Thus any other
representative differs by a coboundary.

On a prescribed bounded lift, a closed
field supported there has **all six
periods zero** as soon as the lift is
interior with room for a disjoint
representative of each coordinate
two-torus. More locally, dualize to
a finite two-cycle and contract in a
containing cubical box. Moving the
vertices to the low face one axis at
a time gives a bounding three-chain
in that box by the prism identity,
including components with no chosen
orientation. Thus the compact topology
of the prescribed four-space limit
uses Surface. Conversely a nonzero
period cannot be implemented by a
background supported on any one fixed
compact set as $d$ increases. This
argument only classifies the support.
It does not imply local independence
of a distant winding insertion.

At the same six periods, the bond signs
of Surface (1) take one representative
to the other with unchanged Haar, adjoint
operator, corrected faces and oriented
source law, after pullback of the sources.
For a change by a closed bond cochain
the four remaining periods of that
cochain act on closed fundamental walks.
For example the cochain on outgoing
bonds through one cut has trivial face
coboundary. A fundamental walk receives
minus one for odd winding in that
coordinate. Every product of traced
walks with odd **total** such winding
therefore integrates to zero against
any unchanged adjoint insertion, even
in an undivided coefficient. This is a
selection rule in the original variables
at each regulator. For compact raw and
lifted products in the vacuum use the
actual endpoint convention of Surface
(3)–(6). No quotient by these signs
has been taken.

## 2. All external labels, including zero vacua

In the notation of External anchors
write $h$ for
$(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})$
modulo two. By Index the adjoint index
is $2h$ modulo four, also for this
flat spin character. The two chiral
kernel dimensions are even. At each
gauge field the mass polynomial of the
vacuum thus starts in degree $h+2j$
for an integer $j\ge0$. Write $p_m$
for its oriented Pfaffian at bare mass
$m$ and $Z_{B,m}$ for the corresponding
integral including all gauge factors.
By External anchors the positive
reference coefficients are
$$
    Z^\natural_{B,0}=[m^h]Z_{B,m}>0                                 \tag{2}
$$
at all sufficiently large retained depths.
There are $8+7\cdot4=36$ labels with
$h=0$ and $7\cdot4=28$ with $h=1$, by
pairing the three electric and three
complementary magnetic bits. For the
last 28 labels $Z_{B,0}=0$ exactly.
Keep the full source polynomial even
at fields with $j>0$.

For clarity, the bounds of External
pressure and Signed split at the same
arguments give
$$
 \begin{split}
 -C(d/a)^4(1+\log\beta)^{33}\beta^{-3/2}
 &\le\log\frac{Z^\natural_{B,0}}{Z_{0,0}}\\
 &\le C(d/a)^3\beta^{-3/8}(1+\log\beta).
 \end{split}                                                       \tag{3}
$$
In particular the logarithm per site
times $\beta$ tends to zero at every
fixed $d$, hence with the prescribed
order also after period selection.
There is no conclusion of a finite
relative partition function from (3).

## 3. Simultaneous external observations

On each of the 64 labels take the
probability law with density
$[m^h]p_m/Z^\natural_{B,0}$ against the
gauge measure in External anchors.
At odd parity also retain the actual
saturated local pair of External sources
(18). More precisely, give each site $x$
conditional mass
$$
             \tfrac12\operatorname{Tr}(\Pi_x P_0),                 \tag{4}
$$
where $P_0$ projects to the kernel at
zero mass and $\Pi_x$ to all twelve
slots there. The conditional masses
sum to one almost surely since $j=0$
under that law. Set them arbitrarily
to a probability on its null set.
For a gauge spectator, expectation
with the site mark is the original
undivided zero-mass insertion
$\lambda^T C\Pi_x\lambda/2$ in units
of (2), by the skew contraction in
External sources. Its marginal in
$x$ is uniform by the compensating
translations in that proof. With a
bounded spectator $H$ and continuous
compact profile $\varphi$, this gives
$$
 \left|\mathbb E\big[H\varphi(ax)\big]\right|
   \le\|H\|_\infty\,\frac{a^4}{d^4}
     \sum_{\substack{x\ \mathrm{in\ the\ cube}\\\mathrm{sites}}}
                     |\varphi(ax)| .                                \tag{5}
$$
We retain the joint law, without
factorizing $H$ and the marked site.

Here are the compactness and contact
steps needed for the **ordered** limits.

1. At every retained fixed period use
   the countable anchored graph of
   External sources §5, including
   fundamental grid walks, shared
   subdivisions and reversals. One
   can include any further prescribed
   countable list of actual polygon
   arguments with the choices of Surface.
   Use one coordinate per path in a
   countable product of copies of
   $SU(2)$, and include the marked site
   at position $ax$ on the physical
   torus in the odd case. These spaces
   are compact metrizable. Weak
   compactness of probabilities and
   countable diagonal extraction give one
   further cutoff selection for every
   period and all labels. All the
   previously convergent joint vacuum
   tests keep their limits. Products on
   actual subdivisions, adjoints under
   reversal and endpoint frame laws
   pass by continuity. Use common
   vertices with their eventual layers.
2. Use the same physical anchored paths
   with compact lift as periods grow.
   In the outgoing wrap representative
   keep the seams outside centered
   compact boxes. The same finite
   marginal argument extracts their
   common period limit. In a countable
   product one may fill missing
   coordinates by the identity until
   each path fits. For odd labels with
   the site retained, (5) shows that
   every compact site test vanishes
   after the two limits. Equivalently
   the joint measures in a one-point
   compactification of the centered
   lift have the site at infinity
   in the period limit. For each
   fixed period integrate compact
   profiles inside the lift, avoiding
   any coordinate ambiguity at its cut.
3. For every fixed number $k$ of clover
   or polar equation rows and $k$
   ordinary rows of External sources
   (14), take their given mixed pairing
   $M^*$. To use its (15) at fixed $d$
   require $d\le\beta^{1/3}$, which
   follows eventually from (1). For
   a fixed compact set require first
   the lower threshold on $d$ for
   the tile in that proof. In field
   order, equations first, the limit
   of the balanced coefficient with
   a continuous graph spectator $H$
   is
   $$
       (-1)^{k(k-1)/2}\det[-M^*_{ij}]_{1\le i,j\le k}
                 \lim\mathbb E H .                                 \tag{6}
   $$
   Use the mass coefficient of the
   **whole** balanced source polynomial
   in odd parity, including its equations
   and contact subtraction. Its constant
   term is zero. In even parity take
   the constant term. The error estimate
   in External sources (17) costs at
   most the spectator supremum times
   a vanishing error. Hence this holds
   first on each sufficiently large
   cube and then in four-space, also
   on the joint position tests in
   that reference. No inverse on
   a singular stratum has occurred.
4. Changing each background by the
   compact coboundary of Surface
   transports (4) unchanged in site
   coordinates. For each finite graph
   disjoint in the limit from the moved
   boundary, pull back the continuous
   spectator by the stabilized signs in
   Surface (5), keeping its endpoint
   convention. No sign stabilization at
   boundary collisions is inferred.
   Indeed on the lift the compact
   change has the same intersections
   whether or not there are other
   sheets outside it. Local adjoint
   readings use the corrected faces.
   In (6) the same proof then applies
   on the original chart. No new
   selection for these sign changes
   is required.

This extension of the fundamental and
balanced readings uses the same nested
selection as the full joint law at
$B=0$. We assert weak convergence
of continuous external graph readings,
without a claim of convergence on all
Borel graphs in nonzero flux, or a
full external interacting hierarchy.
The external coefficient in (2) is
never substituted for the one physical
vacuum. At zero angle that vacuum sums
the original admissible periodic
fundamental fields with the actual
saturations and no phases or extra
periods at either limit.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

# Growing separated probes and the measured link law on one retained history

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the fitted law, the signed branches and the choices
of Retained estimates, with the conditional sampling
of November §§7.1, 8.7.2, 10.1 and 118. The number of
prescribed ordinary rows will be fixed. The number
of distinct conditional differentiations needed on
one long measured path will increase.

* [Retained estimates §§1–5](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Integration (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Sites §§1–4](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Retained §§1–3](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Bonds §§1–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§1–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Passage §§1–3](overlap_division_passage_dec24.md)
  **3bd287a89c41638c7a064e2696c8ba85c6715346**.
* [Fourier §§1–4](overlap_division_fourier_dec25.md)
  **09baae0e88e4283b77593fab9511b444aa374ec3**.
* [Monotone paths §1](overlap_spectrum_paths_dec25.md)
  **91293c030551f52a8dd0dda1db1b60f580dabc15**.
* [Path contacts §§1–2](overlap_mixed_paths_dec25.md)
  **45a79a6b430eff2569d2182a52bee70a07ece9bd**.
* [Equation (1)–(4)](overlap_mixed_equation_dec25.md)
  **4a83a8df65cebcd6310bcd956844edea0a6ed042**.
* [Variation §§1–3](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Signed transfer §4](overlap_antiperiodic_transfer_dec25.md)
  **1a67011c9425be742cd5cff4acbcb73e3a67962d**.
* [Gauge collar](gauge_weight.md)
  **b48862a87ad76d1e70707bb647f582671a73238f**.

## 1. Two sizes of separated groups

Fix the physical period $d$ and the retained level
$t$. Use the variables $a,y,M_{s,N},b_N,S_N$,
the measure $d\rho_t$, the positions and $\varepsilon,
\theta,\lambda$ of Retained estimates. In particular
$$
 y=x+\frac{11}{3\pi^2}\log(a_0/a),\qquad
                        M_{t,N}=a_t/a .
$$
The bare inverse coupling $\beta=\beta_{\rm bare}$
is between fixed positive multiples of $y$ by
Common schedule (1)–(2) cited there and the
bands of Integration. All uses of $N$ below
are on this sequence.

For $m$ original coordinates with $m$ bounded
independently of the cutoff, consider the following
two choices of separation distance $H$ in microscopic
units, as in Moving and Fourier.
$$
 \begin{array}{c|c}
 H & \text{number of additional groups}\\ \hline
 \lfloor a^{-1/100}\rfloor & \le y^2\\
 \lceil\sqrt y\rceil & \text{fixed finite bound}
 \end{array}                                                       \tag{1}
$$
Each group contains a bounded number of coordinate
or event probes. Distinct groups are separated by
at least $H$ and separated from the original word
by at least $H$. When using (4) of Retained
estimates in a group, take lengths with
$M_{N-l_i,N}\le y$ as well as the actual distance
restriction there. On the original coordinates
use length zero. Then if there are $m'$ coordinates
in total including the originals, and $q$ events,
the left side of (1) there is bounded by
$$
 C_{t,d}\exp(-q S_N^{3/2})
       \prod_{\substack{1\le i\le m'\\\mathrm{coordinates}}}
              C y^{\varepsilon/2}
                        M_{N-l_i,N}^{-\theta/2} .                  \tag{2}
$$
The constants can depend on the fixed bounds in
(1). In particular no $C_{t,d}$ is raised to the
number of groups.

To prove this repeat (5) of Retained estimates.
In the first row of (1), for $M_{N-r,N}<cH$
with a sufficiently small numerical $c$, a parent
can meet at most one group in its descendants.
The sum of the dimensionless factors on the
right of (5) there, omitting $y^{-4\varepsilon/5}$,
is then bounded at a parent. At larger ratios
the contribution of the added labels is at most
$$
                         C y^{2+\theta}(cH)^{-\lambda},
$$
bounded in the first row. In the second row of
(1) the count itself is bounded. At a site hit,
sum over the different parent sites using one
cover unit. An entry hitting a site and carrying
a label whose parent is at distance $l$ must have
cover at least $l/(2b_{N-r}+1)$. The sum costs
$C(1+b_N)^4$ and the hit with exponent one is
at most $y^{-\varepsilon/2}$ eventually. Thus
the single-occurrence estimates and rooted sums
in that proof apply, with the same spare cover
for (6) there. The costs of the scalars and
the final labeled exponential are bounded by
$\exp(C(m'+q))$ by summing (5) over labels
and steps. The positive paired calculation
of §4 there absorbs the cost per event into
its second $S_N^{3/2}$ reserve. The cost per
letter is the displayed fixed $C$.

We will use a second bound for errors with
positions no longer separated. Omit all events.
For $n$ arbitrary original coordinates take
all lengths zero and decrease the input radii
by $1/(1+n)$. The hit required in (3) there
holds by summation over all $n$ labels. The
one-site multiplicity in either nonzero paired
sublist is bounded by the exterior dimension.
A repeated original coordinate gives zero after
putting all distinct free occurrences in their
order. The sum of the scalar and exponential
costs is bounded by a constant at the decreased
radii. Removing them gives a bound
$$
        C_{t,d}\exp\{C(1+n)\log(2+n+y)\}.                           \tag{3}
$$
This use of a larger loss is confined to
exponentially small tails. It incurs no extra
factor for the number of output slots.

## 2. A derivative at each selected link

Take $k$ distinct microscopic bonds at pairwise
distances at least $10H$, and $q$ prescribed event
probes with the same separations from one another
and the bonds. All are at least $10H$ from the
$m$ word sites. Use (1) for $k+q$. Differentiation
$\partial_{\rm list}$ is one unit left derivative
per chosen bond, on the undivided ket and its
columns at fixed first output and later choices.
No factor of the gauge density is differentiated
here. With the event $\mathcal B$ of Retained
estimates one has
$$
 \frac{1}{\mathcal Z}
 \int\mathbf1_{\mathcal B}
            \|\partial_{\rm list} T_{I,t}\|\,d\mu
       \le C_{t,d,m} y^{m\varepsilon/2}
                    y^{-k/16}\exp(-q S_N^{3/2}/2).                 \tag{4}
$$

Here are the changes in the proof of Moving (2).
A derivative of a column gives the exterior
multiplication of Moving §2 and one new original
coordinate. By Retained estimates (7)–(8) the
sum of its absolute weights is bounded by
$C_{t,d}a^{9/5}$. Its range in the input at fixed
first output is bounded by a first-step constant
which is less than $H/100$ after delay. No two
chosen derivatives can act on that same entry.
In differentiating the original Majorana polynomial,
the contour, Wilson gap and hopping bounds of
Bonds §2 use the original overlap. The seam signs
have absolute value one. Thus the sum of
partitions with a block of size above one or
with a discarded endpoint beyond $H$ carries
$\exp(-cH)$ with the endpoint weights summed.
The same holds for tails and cross contractions
of equations between the disjoint boxes in
Bonds §§3–4. There are at most $m+2k$ original
letters after expanding the contacts with the
output by exterior multiplication. Use (3)
on each of these errors. The partitions,
ordered resolvents, contractions and polynomial
row bounds of those sections cost together
at most the factor in
$$
 C_{t,d}\exp\{-cH+C(1+m+k+q)\log(2+m+k+q+y)\}.                       \tag{5}
$$
For example a set of derivative bonds on one
Wilson contour gives a sum over orders, with
the absolute endpoint weight bounded by a fixed
power per bond. The total number of such ordered
partitions is at most $k!2^k$. Pairing the new
letters uses at most $(m+2k+1)!$ choices. The
first-column and equation rows use only a fixed
power of $1+y$ per occurrence after delay. The
size of (5) is smaller than half the right side
of (4) whenever errors occur. In the first row
of (1), $H$ grows exponentially in $y$, and
$S_N^{3/2}<y$ eventually. In the second row
$S_N^{3/2}/\sqrt y\to0$ and the probe count is
bounded.

For the remaining terms take $R=\lceil y^{1/32}\rceil$
in Bonds (5)–(7). The Wilson contour and truncated
free inverse in that proof are unchanged. On a good
lift the links after radial tree gauge differ from
one by at most $C R^2\tau(y)$, where $\tau(y)$ is
the startup plaquette threshold. The trace after
the equation hits its other letter must be taken
before the absolute value. Its free part vanishes
by the traceless adjoint generator in Bonds (7).
This yields the $C(R^3\tau(y)+e^{-cR})$ term.
A hit on the output has cost $C_{t,d} R a^{9/5}$
by (7) of Retained estimates, using the absolute
row bound $C R$ for $G_R$. The other uncentered
letter may itself hit the output, at cost
$C_{t,d}a^{9/5}$. Multiple hits use wedge
multiplication in their actual order. There
is no sum of contact costs over the dimension
of an exterior power.

For a surviving separated pair take both
lengths maximal with $K b_N M_{N-l_i,N}\le R/16$,
where $K$ is that of Retained estimates (4).
The two together gain at least the decay factor
$(16 K b_N L_N/R)^\theta$ in the upper bound,
using the true scales and the cap at $t$.
Set all other new lengths to zero and use
(2) simultaneously. A bad box is counted by
one of at most $C R^4$ possible flags. Thus,
with $C_{t,d}$ allowed to increase, each
derivative costs at most
$$
 \begin{split}
 C_{t,d} y^{2\varepsilon}
 \big\{(16 K b_N L_N/R)^\theta+R^3\tau(y)+e^{-cR}
      +(1+R)a^{9/5}+R^4e^{-S_N^{3/2}}\big\}
                         \le \tfrac12 y^{-1/16}.
 \end{split}
$$
Indeed $\theta/32-2\varepsilon>1/16$,
$\tau(y)\le C y^{-1/2}S_N$ with the fixed
startup convention, and $K b_N L_N$ is below
every fixed positive power of $y$ eventually.
Each prescribed event uses (2) once. This
proves (4), with the spare half paying (5).
In particular the constant per derivative,
even one depending on the fixed $t,d$, is
absorbed before multiplying the $k$ bounds.

## 3. Conditional products

Use the conditional variables and successful
chart in Conditional §§1–2, now at $j=J_N$.
All later fields, tags and the first output
are fixed, as are the other microscopic bonds.
The predictor, its choice tests and every
affected elementary gauge factor have finite
range for that step. Choose the within-segment
spacing $d_L$ greater than twice all those ranges,
including the incident plaquettes. Include the
fixed-ratio constants at this index in Integration
(3), including $d_L$, the inverse chart margins,
the Hessian bounds, and every fixed combination
of the constants used in the one-bond estimate.
This is a finite list before delay. No window
of length $H$ needs to be included in that list.

The selected links are independent under the
conditional gauge law. On the tested chart every
affected choice is on its unique branch. In
the notation of Conditional (1) the predictor
price has second derivative equal to a nonnegative
derivative square plus a term bounded below by
$-C'_j\beta(\delta+r_0)$ in fixed unit directions,
where the two small chart radii $r_0,\delta$
are chosen there in that order. This follows by
differentiating the squared Hilbert–Schmidt
distance, with the actual stiffness included
in $C'_j$. The original physical faces give a
strict positive lower Hessian after these
choices and delay. We use the normalized chart
density in Conditional (2). Failure still
requires a fine flag or an actual first noise
event in the indicated window, since
$C'_j\tau(y)$ is below the margins. Thus the
constants of the two-copy argument in Passage
§1 and Fourier (4), and the reciprocal of its
contraction rate, can all be included in the
fixed-ratio list. No test varying discontinuously
with a chosen link is differentiated.

On a stretch where each chosen link occurs just
once, use $b'$ segments at mutual distance at
least $30H$ and at least that distance from the
original word. Within each segment select
$M=\lceil C_1\beta\log\beta\rceil$ bonds with
the preceding spacing. Choose $C_1$ after the
single-index rate, large enough that
$(1-c'_j/\beta)^M\le y^{-1/8}$.
Use enough delay for $C_1d_L\le(1+\log\log y)^{1/10}$
after any fixed numerical factors. For an entry
of a nontrivial irreducible representation of
dimension $n$ the successful mean has norm
at most $1-c'_j\min(n^2/\beta,1)$ by the ball
minorant in Fourier §2. The derivative multiplier
for replacing it by its mean has norm bounded by
$C'_j\min(n/\beta,\beta^{-1/2})$. The sum of
these bounds in a telescoping segment with the
preceding mean contractions is at most
$$
 C'_j\frac{\min(n/\beta,\beta^{-1/2})}
                   {\min(n^2/\beta,1)}
                         \le C'_j .
$$
Here and below $C'_j$ may increase to include
the reciprocal rate. Matrix order is unchanged.
An inverse traversal has the same estimate.

In a failed segment keep the full product and
sum over the $C'_j M$ candidate flags or noise
events. Other successful segments still use
their chart measures with the complementary
tests held fixed. Restore the chart probabilities
before dropping the success restrictions, then
apply (4) once to the combined list. The event
windows leave at least $10H$ of the required
separation. There is at most one differentiation
or one event per segment. With either respective
count bound of (1) on $b'$, the cost per segment
is bounded by
$$
           y^{-1/8} + C'_j y^{-1/16}
                      +C'_j M e^{-S_N^{3/2}/2}
                    \le y^{-1/32}.
$$
Thus against any norm-one test of the output
depending also on the complement of the selected
links we have, for the complete ordered matrix
entry $P$ as in Conditional §3,
$$
 \frac1{\mathcal Z}\left|\int P\,\Lambda(T_{I,t})\,d\mu\right|
       \le C_{t,d,m} y^{m\varepsilon/2} y^{-b'/32}.                 \tag{6}
$$
The linear functional $\Lambda$ may depend on
the fixed choices and first output, with no
dependence on the selected links. No bound for
a multiplier reading those links again is implied.

For a monotone stretch of length
$D_*=\lceil a^{-1/20}\rceil$ use the first row
of (1) and, for fixed integer $u\ge1$,
$$
              b'=\left\lceil400u\log(1/a)/\log y\right\rceil .
$$
This is less than $y^2$ eventually. The length
$b'(d_L M+\lceil300H\rceil)$ is less than $D_*$
after delay. On a monotone common lift of spans
at most half the period the distance is at least
the path length divided by four, up to two
end bonds. Increase the selected spacing by
the fixed factor needed for this conversion.
The power $y^{-b'/32}$ is at most $a^{25u/2}$.
In particular a gain $a^{8u}$ is available
after fixed powers of $y$ and fixed $t,d$ costs.

## 4. Variation on a measured product

For the second row of (1) set
$h_*=\lceil y(\log y)^{3/2}\rceil$.
Let $W$ be a straight ordered fundamental product
of this length or longer, up to one circuit,
or use one such stretch inside a product with
no other use of its selected links. Let $D$ be
the complementary data of Fourier §1, including
all the auxiliary bonds and reference choices
but no function recalculated from the selected
links. With $dg$ probability Haar on $SU(2)$,
for every fixed $A>0$ one obtains
$$
 \left\|(W,D)_*\rho_t-dg\otimes D_*\rho_t\right\|_{\rm TV}
                         \le C_{A,t,d} y^{-A}.                      \tag{7}
$$
Indeed take fixed $b'>32(A+14)$ and reserve
$p_*>A+14$ further selected bonds, with mutual
and segment gaps $100H$. They all fit for large
$y$, since the ratio of $d_L M$ to $h_*$ tends
to zero. Use the smooth cutoff of Fourier §3 at
the reserved bonds. Its change in total variation
is below every power by (2) and the failure
criterion, charged once before summing Fourier
entries. It leaves all the tests at the segment
bonds unchanged. Complement criteria at different
reserved bonds do not depend on each other's
selected link. At a reserved link the derivative
of the log density on the indicated chart costs
$C'_j y$ by Conditional (1). Its cutoff derivative
costs $C'_j$. Differentiate by parts once on
each reserved bond with the eigenvalue $n^2-1$
of the negative group Laplacian as in Fourier
§3. Use (4) whenever a derivative hits the
moving ket. The compact chart support has no
boundary term. The resulting coefficient measure
for $n\ge2$, tested on the complementary data,
has variation at most
$$
     C_{t,d,A}\min\{ y^{-b'/32},(C'_j y/n)^{p_*}\}.
$$
This uses (6) with $m=0$ for the first term.
Fourier inversion in variation costs at most
$n^3$ per dimension by the dimension factor and
entry count. The constant term cancels. Summing
through $y^3$ and above it costs at most
$$
       C_{t,d,A}
          \left(y^{12-b'/32}+(C'_j)^{p_*}y^{12-2p_*}\right),
$$
bounded by $C_{t,d,A}y^{-A}$. Restoring the
cutoff proves (7). For finitely many or a
growing number of products on disjoint chosen
stretches which the complementary products do
not use, telescope as in Fourier §4, paying
(7) once per product. Shared endpoint vertices
are allowed. This is a statement about vector
measures on the retained data.

## 5. The path equation on the entire ket

For the path rows of Path contacts let
$e=a^{-1/2}v^T C^{-1} B_t^T$ be the mixed
equation row there. The factor $C^{-1}$ is
the inverse charge matrix. A single root
uses deterministic weights $c_u$ at endpoints
$u$ with counting square sum at most one.
For each endpoint use the specified signed
adjoint transport of a unit datum. The
absolute column sum for that site is at most
$C_{t,d}a^{12/5}$ by Retained estimates (7).
At fixed first output and tags it depends
on fine links only within the first-step
windows meeting that site, of radius below
$H/100$ in the first row of (1).

Expand the squared output norm in $|\rho_t|$.
For endpoints within $100D_*$ use
$2|c_u c_v|\le|c_u|^2+|c_v|^2$. For more
distant endpoints the last part of the longer
path contains the stretch between $D_*$
and $2D_*$ bonds back. By Monotone paths §1
it avoids the other path and both endpoint
windows at the required margins. Represent
the norm in $|\rho_t|$ by the complete-line
evaluation of Variation (2). Apply (6) with
zero extra slots and $u=1$ in the segment
count. The two column factors summed over
the output index are bounded by
$C_{t,d}a^{24/5}$ and independent of the
selected links. This use of (6) is on a
signed integral. The two contributions give
$$
 \int\|e\|^2\,d|\rho_t|
    \le C_{t,d}a^{-1+24/5}\big(D_*^4+a^8(d/a)^4\big)
    \le C'_{t,d} a^{7/2}.                                          \tag{8}
$$
For several roots at one width the cross
terms vanish by the independent site rotations
of Path contacts §2. The output index is
contracted, so rotations at an output site
also cancel and leave the unmatched adjoint
at a measured root. Sum the squared weights
there, then use Cauchy–Schwarz over the at
most $C(1+\log(d/a))$ widths. The fixed
anchor rays and unblocked profiles have the
same counting budgets as in that section.
Consequently for the combined bounded path data
$$
 \int\|e\|^2\,d|\rho_t|\le C_{t,d} a^{17/5},\qquad
 \frac{1}{\mathcal Z}\int\|(e\zeta)T_{\varnothing,t}\|\,d\mu
                                     \le C_{t,d}a^{3/2}.            \tag{9}
$$
The second estimate is Cauchy–Schwarz with
the variation bound of Retained estimates.
Equation (9) concerns the actual mixed row
on the whole ket, before selection of any
output arguments. A local coefficient depending
on a microscopic clover does not have the path
stretch of this proof.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

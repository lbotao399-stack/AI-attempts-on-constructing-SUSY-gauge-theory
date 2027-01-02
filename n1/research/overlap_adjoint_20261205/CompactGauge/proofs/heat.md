# A shorter heat expansion on the connected cover

## Rectangle and frame inputs

Use the parameters of [pressure.md](pressure.md). This argument
is on its **untwisted** covering integral. The surface comparison
there is essential. Write $s_L(u)=\|1-L(u)\|_{\rm HS}^2$
for each squared chord here, so the peak-divided Wilson density
is $e^{-\alpha E}$ with
$E=\sum_{\substack{p,L\\\mathrm{faces,\ blocks}}}K_L s_L(U_p)$,
where $K_L$ denotes the positive coupling coefficient on that
block. In this calculation use the translated metric from
$-2K_L\operatorname{Re}\operatorname{tr}_L XY$. The curl Hessian
of $E$ at flat links is then $d^*d$ on one-forms, $d$ here
denoting the lattice exterior difference.

We detail the use of the pinned [one-gap tilt](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_path_tilt_dec20.md),
[perimeter proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_path_perimeter_dec20.md)
and [frames](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_path_frames_dec20.md).
Take the full list of real and imaginary matrix entries scaled
by $\sqrt{2K_L}$. Then the single-gap Wilson factor in temporal
gauge is the Gaussian kernel $e^{-\alpha|X-Y|^2/2}$ in those
coordinates. The collar is a nonnegative unit Gram kernel.
For a transverse path average in one block complexify a
signed real coordinate as a polynomial on the real entries,
using the linear transpose and imaginary sign flip on reversals.
Every path uses each unoriented bond at most once. For distance
bound $d_0$ on the lengths and bond probabilities $\pi_e$, the
degree-$j$ Gaussian increment under complex circular noise
of variance $1/\alpha$ has squared norm at most

$$
 (C/\alpha)^j\mathbb E_{\gamma,\gamma'}
           \binom{|\gamma\cap\gamma'|}j
 \le (C/\alpha)^j\frac{d_0^{j-1}}{j!}
            \sum_{\substack{e\\\mathrm{bonds}}}\pi_e^2 .
$$

Indeed a differentiated slot replaces a unitary by a matrix
unit with fixed scale factor, all other slots have norm one.
Orthogonality counts the common bond subsets. Symmetrizing
tensor powers multiplies the two-norm bound by at most
$u^{j/2}$ for the $2u$-norm. These are precisely the two
inputs to tilt (1) with a changed fixed constant. The truncated
exponential of degree $\lceil32(1+|t|)\rceil$ therefore has
relative second moment $\le\exp(C t^2\sum_e\pi_e^2/\alpha)$
for $d_0\le c\alpha,\ |t|\le c\alpha/d_0$. Here the sum is
over the same bonds. Gaussian completion interchanges the
arguments in tilt (2), so tilted kernel ratios telescope on
successive gaps. Cyclic Schatten Hölder as in (3)–(4) uses
nonnegative scalar densities only. The final unprojected to
projected trace ratio is at most $\exp(CN^3\ell)$ by dropping
the last crossing weights and applying the constant-kernel
comparison of pressure.md.

Thus for simultaneous tests in separated cubes, alternating
slab reflection as in tilt (5)–(7) divides the log cost by
the number of copies. Specifically for a grid of side $B$
with $2B\mid N$ the cost per test is $C(1+B^4\ell/N)$ for
the exponential of $c\alpha$ times squared chord of the two
end averages divided by the longitudinal length. This uses
the coordinate Chernoff bound with finitely many signed
coordinates and bounded $\sum_e\pi_e^2$ on the transverse
paths. The reflection step applies trace Hölder to slab
kernels with reflected assignment their adjoints and tangential
weights split equally. The same argument works on closed
walls, integrating each shared variable once.

For the short side $d_0$ of a rectangle, the dyadic connectors
in perimeter §1 grow three offsets to scale
$2^{\lfloor(\log_2 d_0)/2\rfloor}$ at each end, with middle
straight run. The maximum bond probability on scale $h$ is
$4/h^2$, the sum at most $3h$ and the middle squared sum
at most four. Thus the required squared sum is bounded by
the squared sum of the stage two-norms in the triangle
inequality. Sorting paths uses unitary chord invariance. As
in perimeter §2 the two middle slides and the
$O((1+\log d_0)^2)$ connector swaps reduce to smaller
rectangles, with long sides at most $d_0$ for the slides
and $\sqrt{d_0}$ for the swaps. After once expanding the
slide bounds the remaining multiplier is
$C(1+\log d_0)^2 d_0^{-1/4}$, absorbed beyond a fixed straight
threshold. This proves, for one rectangle per distinct
polynomial-size grid cube, with its closed short-side
neighborhood strictly inside,

$$
 \log\mathbb E_{\rm g}^0
  \exp\left(c\sum_{\substack{I\\\mathrm{chosen\ rectangles}}}
       \alpha\|1-L(U_I)\|_{\rm HS}^2/L_I\right)
       \le C\,\#\{I\}
$$

where $L_I$ is its long side. Combine the finitely many
block bounds by Hölder.

Let $r$ be as in pressure.md. On each closed $r$-cube require
all internal rectangle chords $\le K\sqrt{L_I\ell/\alpha}$
and all coarse edge chords $\le(3K+2)\sqrt{r\ell/\alpha}$,
in all representations with fixed large $K$. The rectangle
failure probability in one cube is at most
$C(r+1)^8 e^{-cK^2\ell}$ by using translated larger grids.
At its sixteen corners impose Haar balls of radius
$c\sqrt{r\ell/\alpha}$ about the gauges from the coordinate
paths. Each edge differs by at most three rectangle changes.
Thus the joint event in one cube has probability at least
$c'(r\ell/\alpha)^{8d}$ with $d$ now the Lie dimension.
Reflect this indicator on closed cubes. The single-cube
probability is at most the fully reflected probability to
the power $r^4/V$. Hence for the event $\mathcal G_K$ in all
cubes the negative log probability is at most
$C V r^{-4}(1+\log\ell+|\log\delta|)$.

For its periodic frame average the paths of frames §2, using
the common random dyadic offsets through the last dyadic
length $\le r$ and ending at the lower $r$ corner. Sorting the
prefix at length $h$ costs $C\sqrt{h\ell/\alpha}$ by geometric
summation. For endpoints separated axially by $u$, failure
to meet at length $h$ has probability $\le\min(1,u/h)$.
The two terminal corners if different are joined by boundedly
many coarse edges. The average matrices lie within
$C\sqrt{r\ell/\alpha}$ of the compact embedded product group,
and the averaged transported difference costs at most
$C\sqrt{u\ell/\alpha}$ by summing these geometrically weighted
probabilities. Project to the nearest group element in a fixed
tubular neighborhood. This projection is smooth with bounded
derivative and Lipschitz there after shrinking the tube by
compactness. It intertwines left and right multiplication,
which are ambient isometries. Thus the frame has sup Lipschitz
and differential costs $Cr$ by path length. Bisecting the
product logarithm down to single bonds costs
$C u\ell/\alpha$ per level in the quadratic remainder. This
gives exactly the chord and log-sum estimates required in
pressure.md. On a single rectangle-test box use clamped
dyadic anchors ending at the same corner, needing no coarse
edges, as in frames §3. Chord input $q\sqrt u$ then gives
log-sum bound $C(q\sqrt u+q^2u\log(2R))$ on side $R$.


## Band and variation hypotheses

Use an auxiliary period between $\alpha^4$ and $\alpha^6$
divisible by $18D_k$ at every dyadic scale used below,
$D_k$ the first ternary power at least $k\ell^6$. One largest
divisor suffices. Restore antiperiodicity on **all four** axes.
Take the diagonal spin-color traces, centered by the free values,
of the operators

$$
 L_1=\tfrac14[\log(A^2+1)-B_1-B_1^2/2],\qquad
 L_h=-\int_{1/h}^{2/h}B_y^3\,\frac{dy}{2y}\quad(h\ge2\text{ dyadic}).
$$

Summing through $1/y$ gives $F_y-F_y(1)$ after tracing over
sites. The central spin block is free on the untwisted product,
so it disappears identically in these centered bands. Each
simple block has its own evolution and arbitrary adjoint
dimension. The following checks allow the use of the pinned
analytic estimates. We use $\alpha$ for their coupling and
$a_0$ for their smoothing length.

On a complex chart of length $R\le\alpha^{4/5}$ take log sums
on axial intervals of length $j\le R$ bounded by $q\sqrt j$
and differences of orders $u=0,1,2$ bounded by
$q a_0^{-1/2-u}$, $1\le a_0\le R$,
$q=c/(\sqrt R\,\ell^P)$ with $P\ge4$. Shrink $c$ finitely
often, independently of the cutoff. At band length $h$,
[band (2)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_thermal_flow_bands_dec24.md)
gives for its centered anchors

$$
        |G_x|\le C\ell^C h^{-4},\qquad
        \max_e\sum_{\substack{x\\\mathrm{sites}}}|\partial_e G_x|
                       \le C\ell^C h^{-3}.
$$

In detail, on frequency scale $1/l$ through $l=h$ the
free symbol from pressure.md gives order-$u$ derivatives
of a product of $j\le2$ resolvents bounded by $C_u l^{j+u}$
through $u=6$. The last ball uses the spectral height.
Periodization with the four shifted signs preserves the
kernel one-norm $C l^j$, and the grid count gives row two-norm
$C l^{j-2}$. Between enlarged cutoffs at $l,l'$ telescope
the axial means to $\min(l,l')$ as in pressure.md, using
the cutoff difference one-norm $C/l$. The perturbation
costs $Cq/\sqrt{\min(l,l')}$ on counting one, two and
infinity spaces. The fixed contour and analytic adjoint
action give remainder $Cq^2$. The band proof uses precisely
these bounds to sum at ratio $C q\sqrt h\,\ell$, taking
the two-to-infinity gain on a largest piece. It bounds
two consecutive inverses in that norm by $C\ell$ and
one in the sum norm by $Ch\ell$. Differentiating a trace
with arbitrary bounded site weights inserts one localized
hop derivative of bounded total block sum and distributes
seven inverses around the weights. Use the two-inverse
bounds at the ends, or a single sum bound against a
six-inverse block. The factor $y^6$ gives the two displayed
powers. The number of rows and all adjoint variation norms
are fixed group constants. The real one-sided bound at
$h\ge2$ is $C h^{-4}$ even on rejected patches by negativity
before centering and the free count.

Use the pinned [two-field heat estimates (1)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_heat_dec24.md)
for negative gradient evolution $\Phi_t$ of $E$. The following
are the geometric inputs. At constant directional links the
plaquette is a commutator, so its chord squared starts in
degree four. By translation the force starts in degree three
on constant logs. With added site velocity $d^*X$ the linear
generator is the negative scalar lattice Laplacian. For the
relative links $e^Y\bar U$ take the additional velocity
$d_{\bar U}^*Y$, with
$(d_{\bar U}z)_e=\operatorname{Ad}_{\bar U_e}z_y-z_x$
on the edge $(x,y)$. At constant arrays its divergence starts
in degree two and the site action adds one more degree.
Subtracting constant arrays therefore gives a difference in
every quadratic term of both equations. The nonlinear
remainder is bounded by $C(|X||\partial X|+|X|^3)$ on the
fixed stencil, with shifted norms, by analytic group
multiplication and the bounded bilinear Lie bracket.
The same reasoning gives all its differentiated versions.
The log chart $\log(e^Y e^X)$ incurs a nonlinear segment
cost divided by square root of length at most
$C\sqrt R q^2/a_0$.

Thus the Duhamel argument there uses the unchanged scalar
heat kernel with nonlinear forcing $Cq^2 b_t^{-2}$, one
difference $Cq^2 b_t^{-3}$, $b_t=\max(a_0,\sqrt{1+t})$.
Its integrated cost through two differences of order $j$
is $C q^2\ell b_t^{-j}$, absorbed since $q\sqrt R\ell^2$
is small. For each fixed output order the relative linear
propagator $K_{t,u}$ uses bounds
$C_j l^{-4-j}e^{-c\,\mathrm{dist}/l}$ with
$l=\sqrt{1+t-u}$. The real product Gaussian $Z$ in the
metric above gives axial segment variances
$\le C j(1+t)^{-3/2}$ at length $j$ by summing
the row inner products of $K_t=K_{t,0}$. The polynomial
period costs only powers of $\ell$ in Gaussian maxima.

For each current scale use $B$ equal to the gradient of the
degree-twelve Taylor polynomial of the log collar in face
logs, plus $p$ times any assigned initial band gradients
through this scale, $0\le p\le2$. Keep every invariant of
that polynomial. Its derivative error is $Cq^{12}$ by
smoothness on the positive inner chart. A band force has
bound $C\ell^C h^{-3}$ and its log derivative absolute row
and column sums are $\le C\ell^C h^{-2}$ by the Cauchy
radius $c/(h\ell^P)$ and symmetry of the scalar Hessian.
For the relative flow quadratic term
$\mathcal Q_u(Y,Y)/2$ put

$$
 \widehat M_t=K_t B+
      \int_0^t K_{t,u}\mathbb E_Z\mathcal Q_u(K_u Z,K_u Z)\,du .
$$

The diagonal exponential-chart second derivatives give
$(\Delta_{\rm Haar}+B\cdot\nabla)(G\circ\Phi_t)
=\mathbb E_Z G''[K_t Z,K_t Z]+G'[\widehat M_t]$
on invariant scalars. All contractions are bilinear.
To apply [contracted derivative (1)–(12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_trace_dec24.md)
and [force (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_force_dec24.md)
check the cancellations as follows.

* At flat links the Gaussian expectation is an invariant
  **vector** of a simple ideal, hence zero. This argument
  still applies to groups with a symmetric cubic invariant.
  The relative equation intertwines transported site gauges
  on the two fields. Every pure gauge therefore gives the
  same vanishing and the linearization kills gradients.
  The invariant scalar gradients obey the identical test.
* Under link reversal the relative log becomes
  $-\operatorname{Ad}_{\bar U_e^{-1}}Y_e$ exactly.
  Incoming and outgoing terms in the covariant divergence
  exchange. Reversal of the four axes acts by chirality
  on the spin operator, restoring each shifted cut by signs.
  The linear input and output both reverse. Hence each
  midpoint kernel is even and its first moments vanish.
  Cut off a linear site gauge at a quarter period for the
  constant moment. Its error is exponentially small by the
  heat bound and the band resolvent conjugation at exponent
  $c/(h\ell)$. The latter follows by the contour resolvent
  identity with hop change $O(c/(h\ell))$. This checks the
  affine subtractions in the contracted and force estimates.
* The nonlinear source estimates use the heat bounds just
  given, one difference in a quadratic term and finite
  structure constants. In particular the Gaussian contraction
  at time $u$ costs $C_j(1+u)^{-(5+j)/2}$ after $j$
  differences, by the two row square bounds and one difference.
  No factor sees a growing color dimension.

Consequently, writing $r'=\sqrt{1+t}$ and using superscript
$(1)$ for the linear term in the initial logs, force (5)
applies with

$$
 \begin{aligned}
 \|\partial^j\widehat M_t^{(1)}\|_\infty
     &\le C\ell^C q(r')^{-j}b_t^{-5/2},\\
 \|\partial^j(\widehat M_t-\widehat M_t^{(1)})\|_\infty
     &\le C\ell^C q^2(r')^{-j}/a_0\qquad (0\le j\le2),\\
 \|\delta\widehat M_t\|_1
     &\le C\ell^C((r')^{-2}+q/\sqrt{a_0}+r'q^2/a_0)\|\delta X\|_1,\\
 \|\widehat M_t-K_{t,v}(\widehat M_v-\widehat M_v^{(1)})\|_\infty
     &\le C\ell^C(q(r')^{-5/2}+q^2/(1+v))\qquad(0\le v\le t).
 \end{aligned}
$$


## Depth 1800

Set $\lambda_*=2/3+\epsilon$,
$T=2^{\lfloor\lambda_*\log_2\alpha\rfloor}$.
For either terminal height $y$ start with the bands through
$\min(T,1/y)$. For each centered incoming family of length
$d'$ use the majorant $A_*$ in
[scales (1)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_scales_dec24.md).
Its scalar and absolute summed derivative bounds are respectively
$A_*(d')^{-4}w_{d'}(a_0)$ and $A_*(d')^{-3}w_{d'}(a_0)$,
$w_k(a_0)=1+\sqrt k/a_0$.
For each $I=[0,1]$ at $r'=1$ or $[(r')^2/4,(r')^2]$
at dyadic $2\le r'\le T$, take
$k=\max(d',r')$, $H_x=\int_I G_x\circ\Phi_t\,dt$,
$J_x=(\Delta_{\rm Haar}+B\cdot\nabla)H_x$ with bands in
$B$ through $\min(k,1/y)$. The two children are

$$
 \begin{array}{c|l}
 k & \alpha^{-1}(J_x-J_x(1))\\
 h>k,\ h\le\min(T,1/y) &
 \alpha^{-1}p\displaystyle\sum_{\substack{e\\\mathrm{from}\ x}}
        B_h^{\rm band}(e)\cdot
                \sum_{\substack{z\\\mathrm{sites}}}\partial_e H_z .
 \end{array}
$$

The second line uses each unweighted band gradient at $h$.
Its flat constant is zero. In [iteration (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_iteration_dec24.md)
the two input estimates on the contracted slots are those of
the preceding section. For $r'\le d'$ they give the scalar
factor $C\ell^C(k/r'+(r')^2/a_0)w_k(r')$ relative to
$A_* k^{-4}$ and add $\sqrt{k r'}$ in parentheses in
the derivative bound relative to $A_* k^{-3}$.
For $r'>d'$ the same bound uses the half-time split of
scales §2 and [locality (2)–(7)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_locality_dec24.md).
For clarity, band and heat kernels connect every marked
bond to an anchor with exponential decay at the corresponding
length times $\ell$, up to fixed polynomial factors. This
persists at fixed depth by the product rule and the polynomial
auxiliary geometry. Beyond length times $\ell^4$ the cost
beats every power. On longer smooth input of scale $r'$,
remove the constant logs at the anchor to first order by
the exponential of the linear site gauge cut off on scale
$d'\ell^4$. Group multiplication gives residual logs of size
$C\ell^{-P} d'\ell^4/(r')^2$ and difference bounds
$C\ell^{-P}(r')^{-2},C\ell^{-P}(r')^{-3}$ inside. Cutting off
once more gives the ratio $C\ell^4(d'/r')^2$ on the smaller
domain at smoothing $d'$. The missing constant and linear
terms square the ratio. For $r'\le d'\ell^8$ the original
smooth bound suffices. The derivative argument of locality (7)
uses through six differences on the scalar heat kernel and
fixed linear maps on its components. This checks the longer
scale hypothesis with the present Lie chart.

Thus the majorant factors of scales §2–3 are
$C\ell^C k^{3/2}/\alpha$ and $C\ell^C h/(k\alpha)$.
The velocity sum on a bond is bounded by
$C\ell^C A_*/k$, improved to $C\ell^C A_* q_0/\sqrt k$
at smoothing one and segment constant
$q_0=\ell^{32}/\sqrt\alpha$ by scaling from zero gradient.
Commutators of two translated derivatives are on one link
with bounded structure constants.

We also use [ordered pair (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_pair_dec24.md).
At common final length $D$, a shorter left parameter
$\le D^{1/50}$ and longer right parameter $\ge D^{49/50}$
cost $C\ell^C D^{29/10}$ before the two divisions.
Its early nonlinear mean at $v=D^{1/4}-1$ uses the last
propagation estimate above and omits bands beyond
$b'=\sqrt{1+v}$ at cost $C\ell^C q^2/(b')^2$ by radial
expansion of the force. The two expectations in pair §2
vanish at zero background by the same invariant-vector
argument. This gains $C\ell^C q b'$ by Cauchy, and the
remaining propagated variation has second-mean domain
bound $C\ell^C(b')^{-3/2}$ by the heat kernel. Those are
the group-dependent steps of that estimate. For arbitrary
triples a middle parameter in $[D^{1/50},D^{49/50}]$ saves
$D^{1/25}$ by the displayed scalar factor with weights
canceled. Two adjacent shorter ones cost $D^{5/2}$ and
two longer ones $D^{3/2+1+1/50}$ up to log factors.
An alternating triple contains the indicated ordered pair.
Hence each triple costs at most $C\ell^C D^{9/2-1/25}$.

Here is the improved accounting in
[depth (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_depth_dec24.md).
At $n=1800$ the worst ungrouped growth exponent is
$u=n(3\lambda_*/2-1)=27/5000$. For the child at smoothing
$k$ and the removed constant in units $k^{-4}$, the three
exponents after this reserve are at most

$$
 u+\max\{\lambda_*(3/2-1/25)-1,\,
          \lambda_*(3-1/25)-2,\,\lambda_*-1\}
            =-398639/18750000<-1/50 .
$$

Indeed at $r'\ge k^{1/50}$ use the scalar bound at $a_0=k$.
For smaller $r'$ a seed or second child has no weight.
A preceding first child of parameter $\le k^{49/50}$
costs $C\ell^C k^{2-1/25}/r'$ at smoothing $r'$ before
division, and the outer factor costs $C\ell^C k$.
Otherwise use the ordered pair, including the half-time split
of the inner evolution as in depth §2. These bounds include
all assignments of the bands.

Suppose there are $l$ second children in a history. Lengths
are nondecreasing, so **all** factors $h/k$ telescope to at
most $T$ together. If $l\ge5$ use $u-l+\lambda_*<-7/2$.
For $l\le4$ partition the first children into at most $l+1$
nonempty strings. For a string of $j$ steps from $d'$ to $D$
retain the initial $(d')^{-4}$ in depth (4)–(5). Its relative
factor is at most

$$
 C\ell^C D^4(D/d')^4\alpha^{-j}
                          D^{3j/2-\lfloor j/3\rfloor/25}.
$$

Indeed work on the length-$D$ domains, remove all intermediate
constants, and group consecutive triples. Only at the end
restore the derivative by a single-bond Cauchy cost
$C\ell^C\sqrt D$, the weight at one $2\sqrt D$, the anchor
count $C\ell^{16}D^4$ and the majorant factor $D^3$.
The scalar bound itself is smaller. At a second child
$h/k\le(h/d')^4$ with its own input $d'$. Thus the fourth
powers of the ratios telescope to at most $T^4$ over **both**
types together. The total number of triples is at least
$\lceil(n-l-2(l+1))/3\rceil$. The resulting exponent is at most

$$
 u-l+\lambda_*\left(4(l+1)+4-
             \frac1{25}\left\lceil\frac{n-l-2(l+1)}3\right\rceil\right)
       \le -9112343/2343750<-7/2 .
$$

The largest bound is at $l=4$.
[Exact arithmetic](../checks/depth.py) verifies the inequalities.
All history counts cost $C\ell^C$ at fixed depth.
Finally at terminal heat time $k^2$ the scalar smooth bound
and square of the radial ratio cost $C\ell^C q_0^2/k^3$
per site, by scales (3). At $k=T$ this gives
$C\ell^C\alpha^{-3-3\epsilon}$.


## Transport back to the covering integral

For each dyadic $k\le\max(T,1/y)$ use boxes of side $D_k$,
concentric triples and ninefold enlargements. On the latter
test all internal rectangle chords divided by
$q_0\sqrt{L_I}$. Multiply by a smooth mask of their
$2\lceil\ell^2\rceil$ norm, one through $5/4$ and zero from
$7/4$. Denote by $J(c)$ the number of boxes with maximum at
least $c$. The derivative sum of the mask is at most
$C\sqrt{D_k}/q_0$ by telescoping products. For each fixed
$0<c\le1$,

$$
 \log\mathbb E_{\rm g}^0\exp(c'\ell^{63}J(c))
                   \le C_M V\alpha^{-M}\quad(M>0).
$$

Indeed group boxes by residues in grids of side $81D_k$,
dividing $N/2$, with a centered margin for the short-side
neighborhoods. Per simultaneous witness the rectangle estimate
costs $\exp(C-c''\ell^{64})$, paying a polynomial number
of choices. Expand the exponential of indicators and apply
Hölder over the $O(\ell)$ classes. On $\mathcal G_K$ all
tests pass with maximum below $1/2$ by cutting at coarse walls,
since $9D_k<r$ eventually.

Use [patches (1)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_patches_dec24.md).
Fold the enlarged boxes by the repeated coordinate word
$0,\ldots,9D_k-1,9D_k-1,\ldots,0$ with stationary links one.
The local frame puts every retained array on the required
auxiliary domain since $q_0\ell\sqrt{9D_k}=o(1)$.
All derivatives use the actual central copies in the
original axes. Overlaps agree up to arbitrarily small
inverse powers by locality. For the gauge comparison there
the connecting gauge changes by $Cq_0\sqrt j$ on an axial
run of length $j$ by the segment product bound. Clamping
coordinates and returning by unit steps preserves this cost.
Bisect the products to recover the segment-log bound for
interpolation. On the physical periods move all spin cuts
out of the common patch. The contour resolvent identity
across its boundary and real band conjugation cost
$C k^C e^{-cD_k/k}$ in operator norm near the center,
independent of the larger period.

Let $\mathcal F$ be the masked sum of seeds and
$\mathcal V_p$ the sum of the masked velocities $\nabla H_x$
from all generations before $n$, using only bonds in the
triples. In this notation $W_y=F_y-F_y(1)$ satisfies

$$
 W_y\le\mathcal F+C\ell^{24}J(1)+C\ell^C V q_0^2/T^3 ,
 \qquad \|\mathcal V_p\|_\infty\le \ell^{-3}
$$

with the reverse bound for the scalar if $J(1)=0$.
Indeed rejected boxes use the one-sided seed bound, passing
bands above $T$ use radial scaling twice, and velocities
use the improved estimate and $u=27/5000$.
Every moving bond has all incident chords at most $2q_0$.
Thus the smooth velocity is stationary at the edge of support.

With $c(p)$ equal to $V$ times all removed flat constants
per site, [the divergence calculation (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_folded_divergence_dec24.md)
gives on positive support

$$
 \left|\mathcal F-\mathcal V_p E+
 \alpha^{-1}(\operatorname{div}\mathcal V_p+
      \mathcal V_p\log\prod_f w(U_f)+p\,\mathcal V_p\mathcal F)
     -c(p)\right|
 \le C\ell^C\left(V\alpha^{-3-3\epsilon}+
                        \alpha^{-1/50}J(1)\right).
$$

Here the collar product is over all faces and blocks.
In fact $\nabla H_x\cdot\nabla E$ is the initial minus
final heat value on the interval. A failed join costs
$C\ell^C k q_0^2$ per box. Haar derivatives along translated
unit axes have zero divergence. A differentiated velocity
mask costs $C\ell^C\alpha^{-1+u}$ per transition and replacing
the actual collar gradient costs $C\ell^C\alpha^{-1+u}q_0^{12}$
per site. A differentiated seed mask costs
$C\ell^C\alpha^{-2+u+3\lambda_*/2}$ per box.
Keeping the masks fixed gives the first child for band
length $h\le k$ and the second for $h>k$, with missing
overlaps costing $C\ell^C\alpha^{-1+u}h/k$ per failure.
This uses $h^4$ anchors and the $h^{-3}$ gradient.
Extending constants to all sites costs $C\ell^C\alpha^{-1/50}$
per failure. The terminal generation and final heat values
give the two remaining volume costs as proved above.

Integrate $\dot U=\alpha^{-1}\mathcal V_p(U)$ up to
$p\le2$. The expression before subtraction of $c(p)$
is exactly the derivative of $p\mathcal F$ on this path plus
the log gauge density and log Haar Jacobian derivatives.
Displacement at most $2\alpha^{-1}\ell^{-3}$ gives
$J(1;\Psi_p U)\le J(1/2;U)$ and maps $\mathcal G_K$ inside
$\mathcal G_{2K}$. The area formula and exponential moment give
the upper integral with log error $C\ell^C V\alpha^{-3-3\epsilon}$.
For the lower integral restrict to the image of $\mathcal G_K$,
adding at most $C V r^{-4}(1+\log\ell+|\log\delta|)$.
Thus the second estimate of pressure.md holds with
$\mathcal G=\mathcal G_{2K}$.

For the first estimate there keep in $c_y$ just the free
scalar and the integrated flat contributions from initial
seeds. These constants are independent of the tilt coefficient
before integration because all forces vanish at identity.
For each later contribution of length $k$ at least two
factors $k^{3/2}/\alpha$ occur in its bound, including the
final removal in units $k^{-4}$. All earlier lengths are
$\le k$. Pay remaining growth with $\alpha^u$ and restore
units. Since $k^{-4}(k^{3/2}/\alpha)^2\alpha^u\le
\alpha^{-199/100}$, the first estimate follows. The central
free block contributes its exact free constant. No analytic
extension of the collar at its zero has been used.


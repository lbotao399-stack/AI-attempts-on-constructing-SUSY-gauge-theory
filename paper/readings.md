# Does keeping only the matrices used by the fields help?

[Gauge actions](gauge-weights.md) · [A test on all fine links](support.md) · [Target fields](../formal/overlay/Paper/Target.lean#L49-L78) · [Verification](verification.md)

**Yes for the integral.** At each matter site keep four transports and
six plaquettes. Integrating the other links once gives a scalar weight
that works for every ordered word in the target, including the vacuum.

**There is still a rare event.** Ask whether the retained matrices
come from *some* configuration satisfying the sharp cutoff. The
sharp law gives this event probability one. Its smooth probability
tends to zero on the mesh below. Even the weight obtained after
integrating out the other links has a divergent normalized second
moment. This does not decide convergence of a fixed physical word.
For a [test with a mass in the inverse](valence.md), a common
limit follows directly from the plaquette bounds.

## Which links can be integrated out?

Take $N$ matter sites and $2N$ fine sites per direction. Write
$z=2x+\mathbf 1$ for the fine site belonging to the matter site
$x$, with $\mathbf 1=(1,1,1,1)$. For directions $i\le j$ from
$0,1,2,3$, [read](../formal/overlay/Paper/Readings.lean) takes

$$
\operatorname{read}(U)_{x,ij}=
\begin{cases}
 U_{z,i}U_{z+e_i,i}, & i=j,\\
 U_{z,i}U_{z+e_i,j}(U_{z,j}U_{z+e_j,i})^{-1}, & i<j .
\end{cases}
$$

Here $e_i$ is a unit step. The diagonal determines the entire
overlap matrix. The strict upper triangle determines the field
strengths, since interchanging the directions inverts the plaquette.
Consequently the complete Berezin coefficient is constant at fixed
readings, including the subtraction of six, the order of the fields
and every entry of the mixing matrix.

For prescribed readings $V$, replace only the links $U_{z+e_i,j}$
with $i\le j$. The required values are

$$
\operatorname{fill}(V,U)_{z+e_i,j}
=U_{z,i}^{-1}V_{x,ij}
\begin{cases}
 1,&i=j,\\
 U_{z,j}U_{z+e_j,i},&i<j .
\end{cases}
$$

The unique even coordinate of $z+e_i$ identifies $i$ modulo $2N$.
Subtracting $e_i$ then recovers $x$. Thus the $10N^4$ replaced
links are distinct. No right-hand side uses a replaced link.
Conditional on all other links, left and right Haar invariance
give independent Haar readings **before weighting**. For every
integrable $A$, using normalized product Haar measures,

$$
\int A(U)\,dU=\iint A(\operatorname{fill}(V,U))\,dU\,dV.
$$

## A single weight for all ordered insertions

Use the Wilson weight $W_{\beta,c}$ at inverse coupling $\beta$
with smooth cutoff $c$. Let $A_t$ be the closed set of configurations with every plaquette chord at most $t>0$.
Assume $W_{\beta,c}>0$ on $A_t$. For the continuous sharp action $F$
including its coupling, the [two gauge integrals](../formal/overlay/Paper/ReadWeights.lean)
have exactly the same prescribed matrices.

$$
\begin{aligned}
\operatorname{marginal}(w,V)
  &=\int w(\operatorname{fill}(V,U))\,dU,\\
\operatorname{projected}(V)
  &=\frac{\operatorname{marginal}(\mathbf1_{A_t}e^{-F},V)}
           {\operatorname{marginal}(W_{\beta,c},V)} .
\end{aligned}
$$

On $A_t$ the continuous ratio $e^{-F}/W_{\beta,c}$ has a finite
maximum. The numerator is therefore bounded by this maximum times
the denominator. If both vanish set the ratio to zero. The bound
depends on the lattice.

Write $R(U)=\operatorname{projected}(\operatorname{read}(U))$ here.
For every ordered target word $O$, take the common Berezin
coefficient outside the inner integral, then repeat with $O=1$.

$$
\langle O\rangle_{A_t}
 =\frac{\langle RO\rangle_{\beta,c}}{\langle R\rangle_{\beta,c}},
 \qquad \langle R\rangle_{\beta,c}>0.
$$

The denominator is the ratio of the two integrated vacua. No
division by a Pfaffian occurs, including at a [flat zero mode](flat-modes.md).

The [same formula after the site sum](ordered.md#where-the-remaining-estimate-enters)
centers the insertion before taking either integral. For each
strictly time-ordered product, [at most one more rotation than the
number of fields](ordered.md#read-an-individual-index-without-an-inverse)
separates its possible indices.

## A test that survives the integration

The [event](../formal/overlay/Paper/Liftable.lean) is the inverse
image of a compact set,

$$
\operatorname{liftable}(N,t)=
\operatorname{read}^{-1}\big(\operatorname{read}(A_t)\big).
$$

Every configuration in it has two-link transports admitting a sharp
lift, meaning a fine field in $A_t$ with those transports. Every
$(0,1)$ plaquette at $2x+\mathbf 1$ has chord at most $t$. These
two necessary conditions suffice for an upper bound. For fixed
sufficiently small $d>0$, sufficiently large $\beta$ depending on
$d,c$, $0<t\le d/256$ and $24\beta d^2\le\log N$,

$$
\boxed{\mathbb P_{\beta,c}(\operatorname{liftable}(N,t))
   \le e^{-N^2/130}+2^{-N^4}.}
$$

### First fix just the four transports per site

Let $Z$ be the smooth gauge integral at those transports. The
[restoration map](retained.md) replaces the first link of each
two-link path by the prescribed product times the inverse second link.
Start at any sharp lift. Perturb every link by a matrix of chord
less than $d/256$, then restore the transports. The chord of each
perturbation is still at most $d/256$, because the change at a
replaced link is conjugate to the inverse change at the second link.
The triangle inequality bounds each new plaquette chord by

$$
t+4d/256\le5d/256\le d/32.
$$

Write $v$ for the Haar probability of the open link ball of radius
$d/256$ and $C$ for the maximum of $c$. We have $v>0$ and
$c(g)\ge c(1)/2$ for chords at most $d$. The [product calculation](../formal/overlay/Paper/FibreTube.lean)
uses $64N^4$ auxiliary links and $96N^4$ positive faces. With
$r(g)=\|g-1\|_{\rm op}$,

$$
\begin{aligned}
W_{\beta,c}(U)
 &=\exp\left(96\beta N^4-\frac\beta2
       \sum_{p\ {\rm positive\ faces}}r(U_p)^2\right)
       \prod_{p\ {\rm positive\ faces}} c(U_p),\\
Z&\ge\left[
v^{64}e^{96\beta-\beta d^2/16}(c(1)/2)^{96}
\right]^{N^4}>0 .
\end{aligned}
$$

The lower bound uses $96(d/32)^2\le d^2/8$. Wherever the sum
of squared chords is at least $N^4d^2/2$,

$$
\frac{W_{\beta,c}(U)}Z
 \le\left[v^{-64}\left(\frac{2C}{c(1)}\right)^{96}
       e^{-3\beta d^2/16}\right]^{N^4}\le2^{-N^4}.
$$

The last inequality holds eventually for fixed $d$. The reference
Haar probability has mass one, so the same bound holds after
integrating over this region.

### Rotate a link in a measured plaquette

For the remaining region, [rotate](../formal/overlay/Paper/Visible.lean)
the direction-zero link at $2x+\mathbf1+e_1$. This preserves all
transports and changes the $(0,1)$ plaquette at $2x+\mathbf1$.
Let $B_x$ be the event that this plaquette has chord at most $d$,
and $A_x$ the event that all six faces through the link do.

A rotation of chord $3d$ sends $A_x$ into the complement of $B_x$.
The [six-face estimate](support.md#cost-of-leaving-six-small-faces)
bounds the new weight below by $q=e^{-48\beta d^2}/64$ times the
old one. The other selected links have disjoint sets of incident
faces. For each $x$ the integral of
$\mathbf1_{B_x}+q\mathbf1_{A_x}$ against $W_{\beta,c}$ is at most
$Z$. The inequality persists if we multiply both integrands by
the factors at any subset of the other sites.
[Iteration](../formal/overlay/Paper/VisibleCost.lean) gives

$$
\int\prod_{x\ {\rm matter\ sites}}
 (\mathbf1_{B_x}+q\mathbf1_{A_x})\,W_{\beta,c}\,dU\le Z .
$$

Each failed $A_x$ costs a distinct face of squared chord greater
than $d^2$. Fewer than $N^4/2$ can fail in this region. If all
$B_x$ hold, the product is at least $(1+q)^{N^4/2}$. Hence the
conditional probability from this region is at most

$$
(1+q)^{-N^4/2}
\le e^{-N^4q/(2(1+q))}\le e^{-N^2/130},
\qquad q\ge(64N^2)^{-1}.
$$

Add the two bounds. Multiply by the nonnegative gluino vacuum
factor at the prescribed transports and integrate over transports.
Outside the image of $A_t$ under the transport map the event is
empty. Division by the positive smooth vacuum proves the box.

## Why a uniform second moment cannot work

The projected ratio vanishes outside the event. By
[Cauchy–Schwarz](../formal/overlay/Paper/SecondMoment.lean),

$$
\begin{aligned}
0<\langle R\rangle_{\beta,c}^2
&=\langle R\mathbf1_{\operatorname{liftable}(N,t)}\rangle_{\beta,c}^2\\
&\le\langle R^2\rangle_{\beta,c}
        \mathbb P_{\beta,c}(\operatorname{liftable}(N,t)),\\
\frac{\langle R^2\rangle_{\beta,c}}{\langle R\rangle_{\beta,c}^2}
&\ge\frac1{e^{-N^2/130}+2^{-N^4}} .
\end{aligned}
$$

On the [November mesh](support.md#the-mesh-in-the-november-argument)
take $N_j\ge b^j$ with $b>1$, $\beta_j\to\infty$ and
$\beta_j\le Cj$ eventually for a fixed $C>0$. Choose $d$ small
enough that $24Cd^2\le\log b$. Then $24\beta_jd^2\le\log N_j$
eventually. The threshold tends to zero, so eventually it is at
most $d/256$. The lower bound diverges for every continuous sharp
action, even one that varies with $j$.

The test asks about *every* matter site. Step 14 needs the
[normalized difference](gauge-weights.md#the-exact-comparison-after-integration)
for a fixed number of physical fields with their prescribed
smearing and renormalization. The inequality leaves that limit open.

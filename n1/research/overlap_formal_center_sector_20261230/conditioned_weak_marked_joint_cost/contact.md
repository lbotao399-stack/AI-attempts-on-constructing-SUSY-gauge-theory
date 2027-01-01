# Conditional contact bounds on the marked Green matrix

Use the [same law](README.md) and WR at
b70d138cc8388abcc1c2ef87309e2c3b9f4bdf36, especially WR/coarse
(S8). All traces here are **complex**. Keep the two fixed events,
full clipped hard factors and majority weights, including any
accidental kernels. We derive estimates for the proposed matrix
itself, without inferring an upper bound on it from the lower
comparison $G_x\le C K$ of WR. Only one flux and one protected
sign at a time are used.

## 1. The price of a principal minor

Write $M$ for the minority chirality and on that domain set
$$
 A_Y=M D_Y M=M D_Y^*D_Y M,\quad B_Y=\max(A_Y,t^2 I),\quad
 w(Y)=\sqrt{\det B_Y}.
$$
Use the genuine four-AP massless $D$. The identity uses
$\Re D=D^*D$ and chirality hermiticity. The last equality
with the divided **one**-Majorana density of the protected
event is CE/defects (C1), using all complex minority slots.
No power for the majority exact kernel remains in $w$.

Fix a core $B_R(z)$ and a choice $I$ of $k$ orthonormal
coordinate rows there on $M$. We write $[I]$ for the
corresponding principal submatrix and $P_I$ for the coordinate
projection on the whole domain. Below the rows can be chosen
in Kramers pairs. We only need a fixed orthonormal basis at
each site. Let $S$ be any nonempty finite link mask of size
$m'$ having every selected site among its endpoints.
Typically take one specified outgoing link per selected site.
Let $Y,Z$ be two admitted fillings at the same exterior.
For the second filling use
$$
 K_S=e^{-\kappa d(\cdot,S)},\quad
 \mathcal P_S(Z)=
 \prod_{j\ge1}\left[1+C e^{-c j/m'}
          s_j^\downarrow(K_S B_Z^{-1/2})^2\right]^{1/2}.            \tag{J1}
$$
Use the distance to the nearer endpoint, with the constants in
PI/determinant (D3), enlarging $C$ and reducing $c$ by fixed
factors below. This scalar is finite even at extra kernels. It
does not use a projection onto weak directions, a marked origin,
an observation bin or a statistic at a different height.

Put
$$
 \lambda_N=C(1+\log N)N^{-1979/1000}.
$$
At every cut, for the exact matrix $K_0$ of the question,
$$
 \boxed{\quad
  w(Y)\sqrt{\det K_0(Y,z,x)[I]}
       \ \le\ (2\lambda_N)^{k/2}\ w(Z)\mathcal P_S(Z).
       \quad}                                                      \tag{J2}
$$
Both sides use the same $t$ and the right side is independent
of all spatial and spectral tests at $Y$. No condition on
$\tau_Y$ or the Gram response is needed. The bound still
holds when replacing $F_0$ by any scalar site multiplier in
$[0,1]$ and retaining any of the nonnegative derivative forms
in the coherent matrices.

### The common inverse scale

For $s\in\mathcal J$ and any minority input $v$ supported in
$B_{2s}$, the full-output sign truncation of WR/coarse gives
$$
 s^2\langle v,B_Y v\rangle
   \le s^2(\|D_Y v\|^2+t^2\|v\|^2)\le C\langle v,A_s v\rangle .
$$
Indeed $s\,t=o(1)$ in **both** parities and the error is
$O(e^{-c s})$. We use only the identity and kinetic terms of
$A_s$. The minimum of a positive quadratic form on vectors
with prescribed core restriction has matrix the inverse
of the compressed inverse, by completing the square in the
other variables. Enlarging the extension domain on the left
to the full torus thus gives
$$
 K_s^{-1}\ \ge\ c s^2\left(C_R B_Y^{-1} C_R|_{\mathcal H_R}\right)^{-1}.
$$
At least $19/20$ of the dyadic radii from
$\lceil N^{49/50}\rceil$ through $N^{99/100}$ occur. The
largest retained radius is at least $cN^{1979/2000}$ by
counting consecutive dyadic steps, and there are $O(\log N)$
of them. Averaging the positive-order inequalities and
inverting proves
$$
                K\le \lambda_N C_R B_Y^{-1} C_R|_{\mathcal H_R}.
                                                                    \tag{J3}
$$
We apply the actual diagonal multiplier afterwards, so
$\det K_0[I]\le\lambda_N^k\det(B_Y^{-1}[I])$.
This also holds if the root or field was excluded in WR,
using the zero matrix there.

### A clipped complementary minor

For any positive semidefinite matrix $A$ on dimension $d$,
$0<b\le1$, $B=\max(A,bI)$, and $P$ a rank-$k$ orthogonal
projection, write $C=1-P$, with compressions to their
indicated ranges. Then
$$
 \det B\cdot\det(P B^{-1}P)
 =\det(C B C)
 \le 2^k\det\max(C A C,bI)
 \le 2^k\det\max(A+P,bI).                                         \tag{J4}
$$
The equality is Jacobi's identity or the block Schur formula.
For the first inequality let $L=\mathbf1_{[0,b]}(A)$,
$X=C A(1-L) C$ and $T=C L C$. Thus $C B C=X+bT$.
The $1$-eigenspace of $T$ belongs to $L$, so $X$ vanishes
there. On its orthogonal complement $T$ has rank at most
$k$, since $T-T^2=C L P L C$ has rank at most $k$ and
all eigenvalues are in $[0,1]$. Replace $X$ there by
$\max(X,bI)$. Factoring by its square root makes the added
term $bT$ positive of norm at most one and rank at most
$k$. This costs at most $2^k$. On the $1$-eigenspace both
sides using $\max(X,bI)$ give $b$ per slot. Finally
$X\le C A C$, so use ordered eigenvalues.

For the last inequality let $E$ be the high subspace of
$C A C$ strictly above $b$ in $C$. Compress $A+P$ to
$E\oplus P$. Its determinant is at least
$\det(A|_E)$, with restriction denoting compression,
because the Schur complement on $P$ dominates identity by
positivity of $A$. Multiplying by $b^{d-k-\dim E}$
and comparing eigenvalues proves the claim, including empty
blocks. The proof never uses operator monotonicity of the floor.
The naive inequality $C B C\le\max(C A C,bI)$ already fails
on the equal mixture of the two coordinates of
$\operatorname{diag}(0,1)$ at $b=1/2$.

### Compare to the second field

Use (J4) with $P=P_I$, $A=A_Y$ and $b=t^2$. By
PI/determinant (D3), with the original corrected shift
commutators, $A_Y-A_Z=K_S L K_S$ with Hermitian $L$ and
$s_j^\downarrow(L)\le C_0e^{-c_0 j/m'}$. Because every
tested site is an endpoint, $K_S P_I K_S=P_I$. We have
$$
 A_Y+P_I\le B_Z+K_S(|L|+P_I)K_S,\qquad
 B_Z+K_S(|L|+P_I)K_S\ge t^2 I .
$$
The middle factor has the envelope of (J1). Indeed $k\le12m'$
by the number of complex minority coordinates per endpoint.
For $j>k$ shift the old bound by $k$ by min–max, and otherwise
use $C_0+1$. Thus $c=c_0$, $C=(1+C_0)e^{12c_0}$ suffices.
Compare ordered eigenvalues, factor by $B_Z$, and use
PI/determinant (D4) to bound the square root of the determinant
ratio by $\mathcal P_S(Z)$. This proves (J2) with (J3) and (J4).
The same comparison without the probe gives
$w(Y)\le w(Z)\mathcal P_S(Z)$ in every such fiber.

## 2. The conditional comparison with and without the kernel mark

Let $\mathcal Z(S)$ be all fillings with the given exterior in
the closed corrected collar and with the specified signed
protected index. No removal condition is needed on these
comparison fields. Define the exterior function
$$
 L_S=\inf_{Z\in\mathcal Z(S)}w(Z)\mathcal P_S(Z).
$$
It is positive and finite on relevant fibers, by compactness
and $t>0$. It is measurable by projection of compact sublevel
sets. The comparison after (J2) gives $w(Y)\le L_S$ on those
fibers. Enlarging the admissible comparison family within the
same sign can only strengthen the result.

Let $b_m(Y)$ denote the likelihood of the first-node match
after integrating out $X$ and the design, divided by the
normalizing constant. This is the actual field density
relative to $P_\mathcal A$, so by KC/local (L16) it is
$1+o(1)$ uniformly almost everywhere. We can keep it exactly.
For the mask $S$ write $d\gamma$ for
$$
 b_m(Y)\mathbf1_{\mathcal A}(Y)
 \prod_{p:\,p\cap S\ne\varnothing}
     W_\beta((-1)^{B_p}Y_p)\ dY_S ,
$$
where an incident face contains a masked link and $dY_S$
is product probability Haar. The exterior factors cancel
in conditioning. They remain in the exterior measure.
Use $d\gamma_z=\tau_Y(z)d\gamma$ and define
$$
 c_{S,z}=\frac{\int w\,d\gamma_z}{L_S\int d\gamma_z},\qquad
 c_S=\frac{\int w\,d\gamma}{L_S\int d\gamma}.                      \tag{J5}
$$
Both lie in $[0,1]$, using zero for irrelevant zero-mass
fibers. These are local conditional integrals over the
specified links with the other links fixed. They do not
require that a variation preserve the removal set. They
can equivalently be evaluated as
$1/(L_S E[1/w\mid\text{exterior}])$ with the expectation
under the **true** marked or unmarked conditional law,
respectively. In particular the bounded quantities in (J5)
are defined without a mass insertion. One may drop $b_m$
in evaluating either ratio with $1+o(1)$ relative loss by
(L16), keeping $\tau$ in the first ratio.

Sampling the actual matched field and then the origin gives
a law denoted by $\mathbb P_\bullet$. For fixed $z,I,S$,
conditional on origin $z$ and the exterior, the field has
law $w\,d\gamma_z/\int w\,d\gamma_z$. Integrating (J2) after
taking the infimum gives
$$
 E_\bullet\!\left[c_{S,z}\sqrt{\det K_0[I]}
             \mid z,\text{exterior}\right]\le(2\lambda_N)^{k/2}.
                                                                    \tag{J6}
$$
There is also an **unmarked** version with $c_S$ in the
matched $Y$ marginal at any prescribed center. This uses
$d\gamma$ instead of $d\gamma_z$. The bounds include any
dependence of the principal block on the actual field, all
cuts and any additional tests that only decrease the minor.
The exceptional sets in WR can be kept by assigning zero.
One may even take a measurable supremum of the minors over
the cuts before integrating, by (J2). There is no replacement
of the conditional law by the gauge weight alone.

The following certificate for (J5) uses only the one-point price.
$$
 c_{S,z}\ \ge\
 \frac{\int \mathcal P_S(Y)^{-1}d\gamma_z}{\int d\gamma_z},
 \qquad c_S\ \ge\
 \frac{\int \mathcal P_S(Y)^{-1}d\gamma}{\int d\gamma}.             \tag{J7}
$$
Indeed $L_S\le w(Y)\mathcal P_S(Y)$ on every retained filling.
For instance a relative $\gamma_z$ mass $\ge N^{-a}$ with
price $\le N^b$ certifies $c_{S,z}\ge N^{-a-b}$.
The point of the mark here is that the alternative fillings
also need to carry the given origin in this test. A small
conditional gauge mass alone does not imply the same estimate.
The unmarked version is useful when this extra comparison
is unavailable.

### A bound without a volume factor

Choose a fixed orthonormal quaternion frame of three minority
spin-color lines at each site. Take $I$ to be the two complex
rows of one such line at $w$. Since $K_0$ respects the Kramers
structure, $\sqrt{\det K_0[I]}$ is the diagonal entry in
quaternion units. The coherent vector enters through its
quaternion line. Every other operation in WR/coarse is
equivariant, and the multiplier $F_0$ is real and scalar.
Define
$$
 T=K_0\mathbf1_{(R^{-4},1]}(K_0),\qquad
 d(z,w,x)=\operatorname{tr}_{\mathbb C} T(w,w).
$$
Then $0\le T\le K_0$ and $\sum_{w\in B_R(z)}d=\operatorname{Tr}T$.
Use any prescribed families of at most $N^{o(1)}$ masks per
$(z,w)$ containing $w$ as an endpoint. These can include all
single incident links, all bounded-size masks in a fixed
power of $\beta$ around $z$ with such an endpoint, or an
additional list of larger shapes. Put $c(z,w)=\max_S c_{S,z}$.
By (J6) on the three lines, summing over masks and over
$O(R^4)$ offsets from the random origin, we obtain
$$
 \boxed{\quad E_m\sum_z\tau_Y(z)
    \int_0^1\sum_{w\in B_R(z)} c(z,w)d(z,w,x)\,dx
       \le N^{-1979/1000+o(1)} .\quad}                              \tag{J8}
$$
In this step first condition on the sampled origin, which fixes
all the masks in its list. Each mask uses its own exterior.
No union over the $N^4$ origins is needed. Thus for **any**
$\theta<1979/1000$, the actual score on sites with
$c(z,w)\ge N^{-\theta}$ is $O(N^{\theta-1979/1000+o(1)})$.
The conclusion holds with any further restrictions, even on
fields where a majority kernel is sharply concentrated.
No lower bound on $c(z,w)$ at typical sites has been used.

### Three contacts when the mark cannot be moved

Use any triple of distinct quaternion coordinates in $B_R(z)$,
allowing coincident sites. List at most $N^{o(1)}$ masks
for it, each having the three sites as endpoints. Write $c_I$
for the maximum of **unmarked** $c_S$ over this list. Let
$J_z$ be any selection of whole sites in the ball such that
all triples in those sites have $c_I\ge N^{-\theta}$.
Take $0\le\theta<1937/1000$. Then
$$
 E_m\sum_z\tau_Y(z)\int_0^1
  \left(\sum_{w\in J_z} d(z,w,x)-4\right)_+dx
       \le N^{\theta-1937/1000+o(1)} .                             \tag{J9}
$$
Selections may depend on the field and cut. In particular the
estimate allows the maximizing such set. The constant four
in complex units is two quaternion lines.

Indeed on any compressed set of sites let $Q$ be the compression
of $K_0$ and $q$ its quaternion trace. The third elementary
symmetric function $e_3(Q)$ of its quaternion eigenvalues is
the sum of $\sqrt{\det Q[I]}$ over quaternion triples.
To verify this identity write $Q$ in complex coordinates
with antiunitary $J$ times conjugation, $J$ a sum of standard
skew pairs. Then $QJ$ is skew, and
$\operatorname{Pf}((1+uQ)J)=\prod_i(1+u\lambda_i)$ since
both sides square to the same determinant and are one at zero.
In its multilinear expansion every remaining identity factor
uses a whole pair. Moving whole pairs across one another has
positive sign. The selected principal Pfaffians are nonnegative
by the same identity on the compression, giving the asserted
sum. This argument is an auxiliary identity and fixes no new
physical Berezin convention.

Since the eigenvalues are in $[0,1]$, summing over three
distinct ordered indices yields
$6e_3(Q)\ge q(q-1)(q-2)$ for $q>2$, so
$(2q-4)_+\le6e_3(Q)$. Use $T\le K_0$. Bound the sum over
selected triples by $N^\theta$ times the sum of minors
weighted by $c_I$ over **all** triples. Drop $\tau_Y(z)\le1$
and now pay $V$ for the centers. The unmarked (J6) at $k=6$
costs $(2\lambda_N)^3$ per mask. There are only
$O(R^{12})N^{o(1)}$ mask tests per center. This gives
$3(1979/1000)-4=1937/1000$ in (J9). This reasoning also
works on a fixed finite union of such classes with four
complex units per class.

## 3. Certifying the comparison on genuine exterior classes

Fix $m'\le m_0$ independent of $N$, $A_0>0$ and $b\ge0$
fixed. Suppose **one** filling $Z$ in $\mathcal Z(S)$ satisfies
$$
 \begin{split}
 &\mathcal P_S(Z)\le N^b,\qquad
 \beta\!\sum_{p\ {\rm incident}}
 (1-\tfrac12\operatorname{Tr}((-1)^{B_p}Z_p))\le a\log N,\\
 &\text{all incident corrected angles are at least }
       \beta^{-1/2}\text{ inside the positive wall},\\
 &\text{a product Lie cube of radius }\beta^{-A_0}
   \text{ at }Z\text{ stays in the retained event up to null sets}.
 \end{split}                                                       \tag{J10}
$$
Then $c_S\ge N^{-a-b-o(1)}$ almost everywhere on such exteriors.
Different triples can use different witnesses at the **same**
corresponding exterior. With $a+b<1937/1000$ use (J9)
for any slightly larger $\theta$ below that threshold.

Shrink the cube to radius $\beta^{-A_0-3}$.
KC/probes after (P8) bounds the convolution from below by
$c d^3 e^{-C/d}$ at angular slack $d$ from its positive wall.
There are at most $6m_0$ affected faces, with slack on the
small cube at least $\beta^{-1/2}/2$. Thus after removing
the common Wilson constants, the incident product is at least
$N^{-a-o(1)}$ there by the Lipschitz bound for the Wilson
trace. Its upper bound on all fillings is one.

The average of $w$ on this cube is at least $N^{-o(1)}w(Z)$.
Freeze both singular frames of $D_Z|_M$ strictly above $t$.
The compressed determinant times $t$ per omitted complex slot
has modulus $w(Z)$ at the center, and modulus at most $w$
at every real point. On a fixed complex polydisk its modulus
is at most $e^{C(1+\log N)^2}w(Z)$ by CF/response (R4) with
fixed mask size, using series rank cost $O(m'j)$ at order $j$.
Take the real component in the phase of the center.
Taylor truncation at degree $\lceil(1+\log N)^3\rceil$
costs $\le e^{-c(1+\log N)^3}w(Z)$ by Cauchy estimates.
By Markov in each coordinate a subcube of relative side at
least a constant times the inverse squared degree retains
half the polynomial's maximum modulus. This proves the
assertion including the Haar chart Jacobian. The small
cube has Haar volume $N^{-o(1)}$.
Use KC (L16) for $b_m$ and $L_S\le w(Z)N^b$ to conclude.
Fubini applies to the original measures. No evaluation of
a conditional density at a null witness point is required.

For (J8) require $\int \tau_Y(z)\,d\gamma>0$ and an extra supplier.
If the mean of $\tau_Y(z)$ on the small cube with density
$w\,d\gamma$ is at least $N^{-d}$ times its mean on the
whole conditional support with density $d\gamma$, then
$c_{S,z}\ge N^{-a-b-d-o(1)}$ by the same proof. This
comparison must not be dropped. Formula (J7) is a separate
way to certify (J8) without continuity of the origin.

For example use one outgoing link at each of at most three
sites. The corrected support has chord at most $1/120$,
so the sum of incident deficits is at most $18/(2\cdot120^2)$.
When $\beta/\log N\to3/\pi^2$ the action allowance $a=1/4000$
suffices. Otherwise use the actual slope bound. A fixed
number of singular values in (J1) bounded by $C_j N^{b_j}$
with constant tail costs at most $\sum_j(b_j)_++o(1)$
in log base $N$. Count both slots of every Kramers pair.

**Nonempty in every label.** At the smooth protected anchor
$Q$ of PI/diffuse (F3), the opposite chirality has no exact
kernel. The gap there is $c/N$. On this chirality the signed
covariant Laplacian satisfies
$L_Q+N^{-2}\le C A_Q\le C B_Q$ by F/anchors and the face caps
$O(N^{-2})$. The diagonal of $(L_Q+N^{-2})^{-1}$ has
uniformly bounded trace by integrating the diagonal heat
bound $C\min(1,v^{-2})$ of F/anchors. Therefore
$$
 \|K_S B_Q^{-1/2}\|_{\rm HS}^2\le C\operatorname{Tr}K_S^2\le C'm',
 \qquad \log\mathcal P_S(Q)\le C''m'.                              \tag{J11}
$$
This argument also applies within maximum link distance $N^{-4}$
of $Q$, by uniform signed resolvent continuity and the gap
on the opposite domain. For any mask of up to three links and
such an exterior use the anchor values on that mask. The
radius $\beta^{-2}$ cube there has corrected face chords
$O(\beta^{-2}+N^{-2})$. PI/geometry (G2) excludes the stated
repairs on all masks of $o(\beta)$ links by the $o(1)$
regional energy, and the index stays fixed. These exteriors
certify (J10) with arbitrarily small positive $a,b$ at large
$N$. The neighborhood has positive measure in the actual
matched law. This only shows realizability. It does not
quantify bulk probability or an intersection with large
score events.

For a variant requiring the witness neighborhood only in
the **full** signed index event, prove (J9) in that law
without matching, then restrict by positivity and KC (L16).
The tested matrix can still use the original exclusions
by setting it to zero where necessary. Only the error in
(J9) is multiplied by $(1+o(1))Q_{\mathcal A^*}(t)/
Q_\mathcal A(t)$. KC (T7) gives a subpower ratio under its
PI hypotheses and $Q_\mathcal A(t)/Q_\mathcal I(t)\ge
N^{-51/100}$. No such lower bound is asserted here.

## 4. What simultaneous failure would require

Use (J8) first, then (J9) on the sites it missed. Among
those sites take a subset of maximum total $d$ satisfying
the triple test. Its expected cost is at most $4+o(1)$.
For every leftover site of positive $d$, adjoining it
must introduce a failed triple. This is a restriction on
the leftover set. The tests need not be necessary for
concentration itself.

One may instead cover the remaining sites by classes passing
the triple test. If their minimum number is $n_z(Y,x)$,
using individual quaternion rows as vertices when a whole
site fails, the total cost is at most
$$
                     4 E_\bullet\int_0^1 n_z\,dx+o(1) .           \tag{J12}
$$
Subdivide a cover into disjoint classes. The sum of their
positive excesses is bounded by the **same** sum over all
successful triples in the proof of (J9), each used at most
once. For individual quaternion rows use their diagonal
contributions to $T$. All optimizations are over finite
families. One may exclude any sites already charged by a
different argument, adding their cost separately.
There is no estimate here that the resulting number is
typically bounded.

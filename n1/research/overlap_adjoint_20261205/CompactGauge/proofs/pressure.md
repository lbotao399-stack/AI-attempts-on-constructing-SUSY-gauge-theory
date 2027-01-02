# Pressure in the summed gauge law

## Two regularized heights

Take $N=32\cdot3^i$, $V=N^4$, $g_o^{-2}=K_o\alpha$ on every
kinetic orbit with fixed positive $K_o$ and $\alpha/\log N$ in a
compact subinterval of $(0,\infty)$. In this calculation
$\ell=1+\log\alpha$, $\epsilon=1/500000$. Use the actual four
antiperiodic cuts and periodic gauge integration with background one.
Use the same field normalization as [finite.md](finite.md). Remove
only the common plaquette peaks in integrals compared below.
Write $d\mu$ for this unnormalized gauge measure, $Z_m=\int p_m\,d\mu$
with $p_m$ the oriented Pfaffian, $\mathbb P_m$ for its probability,
and $\mathbb P_{\rm g}$ for the pure probability. In particular the
gauge-only partition is $Z_1$.

For $A=\mathrm{chir}\,D$, put

$$
 \begin{aligned}
 B_y&=y^2(A^2+y^2)^{-1},&
 F_y&=\tfrac14\operatorname{Tr}
       [\log(A^2+y^2)-B_y-B_y^2/2],\\
 s&=2^{-\lfloor(19/25)\log_2\alpha\rfloor},&
 \omega&=2^{-\lfloor(7/16)\log_2\alpha\rfloor},&
 L_y&=\log\int e^{F_y}\,d\mu .
 \end{aligned}
$$

For any fixed $b_0>0$, $0\le m\le e^{-b_0\alpha}$, the bounds are

$$
 \begin{aligned}
 -C V m^2/y^2&\le L_y-\log Z_m\le C V\ell^C
 \begin{cases}
       \alpha^{-3-3\epsilon}&y=s,\\
       \alpha^{-7/4}&y=\omega ,
 \end{cases}\\
 D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
       &\le C V\ell^C\alpha^{-199/100},\\
 V^{-1}\mathbb E_m\operatorname{Tr}B_z
       &\le C\ell^C\alpha^{-4-3\epsilon}\qquad
                       (0<z\le2e^{-b_0\alpha}).
 \end{aligned}
$$

Here $D_{\rm KL}$ is relative entropy. These estimates are after
the complete component and lift sum. A sector can have zero
massless vacuum.

## The surface comparison

Use [the component and correction indices](index.md). A flat
component array is specified up to based site changes by a
commuting holonomy tuple. Every based orbit has $|F|^{V-1}$
elements. For each tuple the central solutions, when present,
have $|\operatorname{im}d_A^1|$ edge-relift copies per class.
The relative multiplicity of these copies and the trivial case
is bounded above and below by fixed positive constants. In fact
$|\operatorname{im}d_A^1|=|\Gamma|^{4V}/
(|\operatorname{im}d_A^0|\,|H_A^1|)$,
$|\operatorname{im}d_A^0|=|\Gamma|^V/|H_A^0|$.
The cohomology orders are bounded on the one-cell torus with
the same local system, by subdivision. Also $|H_A^2|\le|\Gamma|^6$.
Thus after removing the same multiplicity everywhere there are
boundedly many integrals with bounded weights. The untwisted,
uncorrected covering integral occurs with weight one. Keep its
full torus-link integration, including all the allowed angular
sheets.

For $p\in[0,2]$ let $I_y(p)$ be the integral of $e^{pF_y}$ in
this multiplicity convention and $I_y^0(p)$ its untwisted
covering term. Uniformly,

$$
  I_y^0(p)\le I_y(p)\le e^{C N^3\alpha^C} I_y^0(p).
$$

Here is the proof, including the effect of the nonlocal scalar.
Cut the four periods at coordinate gaps. Inside the resulting
rectangle choose parallel component frames and central edge
primitives, since the cube is contractible. The links there have
product covering Haar, and all uncut face weights are the ordinary
ones. Drop the cut faces, each bounded above by one. For the
scalar use a sum of bounded real local functions with radius
$R=\lceil\alpha^6\rceil$ and error at most $V e^{-c\alpha^2}$.
Indeed truncate the sign through $\lceil\alpha^2\rceil$ and
expand the log and the two rational functions in powers of
$(1-A^2)/(1+y^2)$ through $\lceil\alpha^{15/4}\rceil$.
The ratio is at most $(1+y^2)^{-1}$, so polynomial prefactors
times $e^{-c y^2\alpha^{15/4}}$ suffice. The perturbed ratio
remains below one and telescoping all powers costs a polynomial
times the sign tail. The range is $O(\alpha^{23/4})<R$ eventually.
Take diagonal traces of these polynomials. They are $O(1+\ell)$
per site on every admitted completion. They are gauge invariant
and invariant under axis reflections including the spin change.
Indeed a reflected Wilson stencil is unitarily intertwined using
the spin reflection, and $A^2=D^*D$ has no orientation sign.
Move spin signs outside each local ball by a seam change.

Delete the local summands within $2R$ of a gap or its opposite
half-period gap on any axis. Their total log cost is
$O(N^3 R(1+\ell))$. All remaining summands are functions of
interior covering links. In a partially open array define them
by these same polynomials. The bound on deleted terms is needed
only on the initial and final admitted tori. The remaining sum
is exactly mirrored between the two halves in any direction.

Close one direction at a time. Include all tangential face
weights with half powers at a slab end. The one-gap operator
$T$ on transverse links is the product crossing kernel with
these factors, projected by the site gauge average. The
unweighted-gap operator $T_0$ has the same end factors and
constant crossing kernel. Both are positive and

$$
                  0\le T_0\le e^{C N^3\ell}T .
$$

Indeed convolution by each covering weight is positive, with
constant eigenvalue at least $c\alpha^{-d/2}$ by a ball of radius
$c/\sqrt\alpha$. Its rank-one constant projection therefore has
this positive-order comparison. Tensor, apply the gauge average
which commutes with the convolution product, and sandwich by the
end multipliers. The same argument works on transverse rectangles
having other open directions. With $M$ the kernel of one half,
including its interior scalar, reflection gives the other half
as $M^*$. The relevant trace is
$\operatorname{Tr}(T_0 M T M^*)$. The displayed inequality
replaces $T_0$ by $T$ at the stated cost, since $M T M^*$ is
positive. No positivity of $M$ is required. Repeating on all
four axes and restoring the discarded scalar proves the bound.
All these surface costs per site beat every power of $\alpha^{-1}$.
This use of cutting is confined to an **upper** integral. It
does not change the physical law used in an estimate of sources.

## The scalar estimates on the covering product

For the untwisted covering term use [the heat calculation](heat.md).
Let $r$ be the largest ternary power through $\delta\alpha/\ell^2$
with fixed sufficiently small $\delta$, and $\mathcal G$ its
periodic frame event there. For $y=s,\omega$ it gives a number
$c_y$ such that

$$
 \begin{aligned}
 |\log I_y^0(p)-\log I_y^0(0)-p c_y|
       &\le C V\ell^C\alpha^{-199/100},\\
 \log I_y^0(1)-\log\int_{\mathcal G} e^{F_y}\,d\mu^0
       &\le C V\ell^C\alpha^{-3-3\epsilon}.
 \end{aligned}
$$

Here $\mu^0$ is the pure covering integral and $c_y$ includes
the free scalar. We verify the removal of the small-value floor
on this event, adapting [the form estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_path_form_dec20.md)
and [the disk argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_path_floor_dec20.md).

Use the periodic frame of heat.md with edge logs $X$.
For $|z|\le4$ consider $A(z)$ on links $\exp(zX_e)$, using
inverse reverse hops and the fixed sign contour. At $z=0$,
$|A(0)|$ is scalar with square

$$
 \tfrac12+
 \frac{w-1}{2\sqrt{(w-1)^2+
             \sum_{\substack{\mu\\\mathrm{axes}}}\sin^2 p_\mu}},
 \qquad w=\sum_{\substack{\mu\\\mathrm{axes}}}(1-\cos p_\mu).
$$

Its count below $t$ is at most $C V t^4$ by the unique linear
zero of the modulus and the half-mesh grid. Let
$\Lambda=|A(0)|+1/r$. Then

$$
 \|\Lambda^{-1/2}(A(z)-A(0))\Lambda^{-1/2}\|
 \le C(\ell\sqrt{r/\alpha}+\ell^2r/\alpha)\le1/32.
$$

For a linear image $Y$ of directional logs its moving average
through $h$ has norm at most
$C(\sqrt{\ell/(h\alpha)}+\ell^2/\alpha)$ by the frame bound.
Between two dyadic bands of $|p|+1/r$ of scales $u\ge v$ the
change on doubling the average costs $C\min(1,hu)$ times
that bound, by translating both cutoffs. Telescope through
$1/u$. After the two weights this gives
$C(\sqrt{\ell/(v\alpha)}+\ell^2/(\alpha\sqrt{uv}))$.
Sum squares in the two triangles of $O(\ell)$ bands. Free hops
and contour inverses commute with the weights, and beyond the
linearized adjoint the operator remainder costs $C\ell/\alpha$
before the weights by the fixed contour. Choose $\delta$ after
the frame constant.

Normalize by $\Lambda^{-1/2}$ on both sides and split at free
modulus $1/r$. The high compression has least singular value
$\ge15/32$ and the low Schur complement $S(z)$ norm
$\le17/32+1/480<1$. Both triangular inverses have norms
$\le16/15$. Thus in increasing singular order
$\sigma_j(A(z))\ge r^{-1}(15/16)^2\sigma_j(S\oplus B_{22})$
with $B_{22}$ the high compression. Enlarging the low space
through $\max(1/r,4t)$ gives a count $\le C V(t+1/r)^4$ below
$t$ by the same comparison. For real $z$ in
$[1-\alpha^{-6},1]$ let $C_m(u)$ denote the Pfaffian with
singular values floored at $u=1/(8r)$ before taking their
product to the half power. The circle identity gives

$$
 \log(C_m(u)/p_m)(U(z))
        \le-\tfrac12\log|\det S(z)| .
$$

The ratio decreases with mass. At zero only the low complement
can contribute. The determinant has modulus at most one on
the complex disk, and negative log at zero at most $C V/r^4$
by summing $\log(1+1/(r\sigma))$ with the free count. Jensen
on radius $7/2$ bounds the zeros through radius three by
$C V/r^4$. Divide out their disk factors inside a zero-free
circle of radius between two and three. The positive harmonic
remainder costs at most three times its value at zero on the
real interval by Harnack. Each disk factor costs $C+6\log\alpha$
in mean negative log there by integrating the real distance.
At least half the interval therefore costs at most $C V\ell/r^4$.

Undo the same frame after changing $X$ to $zX$. The difference
from the identity map on links has sup Lipschitz and differential
bounds $Cr\alpha^{-6}$ by the frame estimate, also for two
fields on the event, using the ambient matrix distance. Thus
the map is injective. In translated axes its log Jacobian costs
$CVr\alpha^{-6}$ by the trace series. All changed faces are in
a fixed smaller positive chart. The log gauge weight changes by
$O(V\alpha^{-5})$, and the floored log by $O(Vr\alpha^{-6})$
from the contour norm estimate. Integrate over $z$ and change
variables before enlarging to the full positive integral. This gives

$$
          \int_{\mathcal G} C_0(u)\,d\mu^0
                   \le e^{CV\ell/r^4} Z_0
$$

in the same multiplicity convention. No such comparison on an
individual twisted zero-mode component has been assumed.


## Pressure and a compressed inverse

For a singular value $x$ let $u'=y^2/(x^2+y^2)$,
$\rho=m^2/y^2\le1$. The scalar inequality

$$
       \log(1-(1-\rho)u')+u'+(u')^2/2\le2\rho
$$

follows by keeping the first two negative terms of the series.
It gives $\log p_m\le F_y+C V m^2/y^2$ since the massive
squared singular value is at most $x^2+m^2$. Conversely on the
frame event $F_y-\log C_0(u)\le C V\ell(y^4+r^{-4})$.
Indeed per slot below $y$ the cost is at most
$\tfrac14\log(2y^2/u^2)$, above it at most $(y/x)^6/12$
by $y\partial_y F_y=\operatorname{Tr} B_y^3/2$.
Sum doubling bands with the framed count. Now use the surface
estimate, the second heat inequality, the floor removal and
$Z_m\ge Z_0$. This proves the first bounds.

Jensen bounds relative entropy by
$\log\mathbb E_{\rm g}p_m^2-2\log(Z_m/Z_1)$.
Apply the scalar inequality at $s$ and the first pressure
comparison. The extensive constant cancels between $p=2,1,0$
by the first heat bound and the surface estimate. This proves
the entropy assertion. Put $v=e^{-b_0\alpha/2}$. Then
$\log(Z_v/Z_m)\le C V\ell^C\alpha^{-3-3\epsilon}$ by the
same scalar upper bound and $L_s$. Each singular value through
$e^{-3b_0\alpha/4}$ contributes at least $b_0\alpha/16$ to the
log Pfaffian ratio, all others nonnegatively. The expected log
ratio is at most the log integral ratio, also at $m=0$ by
restricting to positive density. Other $B_z$ eigenvalues are
bounded by $4e^{-b_0\alpha/2}$. This proves the trace bound.

For later use let $0<m\le e^{-b_0\alpha}$, $t=m/\sqrt{1-m^2}$.
For a site set $I$, also denoting restriction by $I$, put
$M=I(A^2+t^2)I^*$, $f(u)=(\omega^2/(u+\omega^2))^3$,
$\Phi(u)=-\log(1-f(u))$. Then

$$
          \mathbb E_m\operatorname{Tr}\Phi(M)
                       \le C |I|\ell^C\alpha^{-7/4}.
$$

Indeed replacing $A^2$ by $A^2+t^2$ in $F_\omega$ costs
$C Vt^2/\omega^2$. Subtract a quarter log of the latter
operator. With $z=\omega^2/(u+\omega^2)$, four times the
difference per slot is
$\sum_{\substack{j\ge3\\\mathrm{log\ series}}}z^j/j\ge\Phi(u)/3$.
Use $p_m=(1-m^2)^{dV}\det(A^2+t^2)^{1/4}$, Jensen and the
first pressure estimate. Scalar convexity in each extended
compression eigenvector bounds the compressed trace by the
restricted diagonal sum. The expected site trace is constant
in the full probability by translation with seam changes.

For $S=\exp(c\omega\varphi)$, real site function $\varphi$
of Lipschitz constant one and $c$ small, each of $M^{-1}$ and
$(SMS^{-1})^{-1}$ splits into rank at most
$9\operatorname{Tr}\Phi(M)/h$ and norm at most $14\omega^{-2}e^h$
for $h\ge1$. In fact for $Q=M+\omega^2$,

$$
 \|Q^{-1/2}(SMS^{-1}-M)Q^{-1/2}\|\le C(c+c^2)\le1/2
$$

by expanding the square of the conjugated full $A$, using
$\|A I^*Q^{-1/2}\|\le1$ and the exponential row and column
bounds for $A$. Extend $\varphi$ by the infimum of value
plus distance off $I$. Thus $R=(SMS^{-1}+\omega^2)^{-1}$
has norm at most $2/\omega^2$ and Schatten three-norm at
most $2\|Q^{-1}\|_3$. For $G'=1-\omega^6 R^3$, the sum of
positive log singular values is at most
$\omega^6\|R^3\|_1\le8\operatorname{Tr} f(M)$, while
$-\log|\det G'|=\operatorname{Tr}\Phi(M)$ by similarity.
Discard the singular directions below $e^{-h}$ in its inverse
and multiply by $R+\omega^2R^2+\omega^4R^3$. This proves both
claims, setting $\varphi=0$ for the ordinary inverse.


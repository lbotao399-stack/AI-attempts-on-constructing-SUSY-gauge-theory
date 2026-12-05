# A massless negative reflected form for the interacting adjoint overlap

Issue #305, B02. Li Botao (operator), OpenAI Codex (derivation). Input main `8eb6d9e86847620e00443d918b8a268b81560fa4`. Use the gauge weight $W_\beta$, the single adjoint Majorana field, its positive quadratic exponent, and the antilinear reflection $\Theta$ of [the physical source definition, (1), (2), (9)–(17)](sources20_temporal_forms.md). Space and links are periodic; the fermion is antiperiodic in time.

**Claim.** On the thermal $6^4$ lattice, for every finite $\beta\ge0$ there is a finite linear combination of even, positive-time gauge-invariant slice words with strictly negative normalized reflected form at gluino mass $m=0$. The same construction applies to each real $m\ge0$ with $m\ne1$. The words use degrees $7776$ and $7774$. This tests the exact finite-spacing alternative of B02. The other alternative asks for a bound tending to zero for fixed renormalized physical source families as the spacing tends to zero.

## Integrating the two halves

Write $X_t$ for all spatial links on time slice $t$, $V_t$ for the temporal links from $t$ to $t+1$ (modulo six), and $B(X_t)$ for the product of its spatial plaquette weights. Let $K(X_t,X_{t+1})$ be the integral over normalized Haar $dV_t$ of the product of the mixed plaquette weights in that layer. All are real, continuous and nonnegative. $K$ is invariant under independent gauge transformations of its endpoint slices. For the positive history $X=(X_1,X_2,X_3)$ let
$$
 W_+(X)=B(X_1) B(X_2) B(X_3) K(X_1,X_2) K(X_2,X_3).
$$
For the negative history $Y=(X_0,X_5,X_4)$ one has the same formula $W_+(Y)$ since $K$ is symmetric by temporal-link inversion and plaquette inversion. Integrating the six independent layers gives the full pure gauge density
$$
 W_+(X) W_+(Y) K(X_0,X_1) K(X_3,X_4).
$$
Thus the four boundary spatial slices are $0,1,3,4$; the two interiors are $2,5$.

Let $h_1,h_2$ be nonnegative continuous invariant bumps of the positive interior slice and define their boundary integrals
$$
 L_i(X_1,X_3)=\int dX_2\,W_+(X)h_i(X_2),\qquad i=1,2 .
$$
For any bounded continuous invariant boundary bump $b(X_1,X_3)$ the scalar
$$
 f(X)=b(X_1,X_3)\big[L_2 h_1(X_2)-L_1 h_2(X_2)\big]
$$
satisfies $\int dX_2\,W_+(X)f(X)=0$ on every fiber, including empty fibers. Let $F$ be $f$ times the ordered product of every positive-half coordinate. Its degree is $3\cdot6^3\cdot4\cdot3=7776$. The slice products are gauge invariant by determinant one. The reflected top product covers every negative coordinate, with the donor order reversal, spin reflection and thermal seam signs. Its product with the positive top product equals the full oriented top product up to a fixed unit sign. Hence the Berezin integral in $\langle\Theta F F\rangle_m$ uses the constant coefficient one of the exponential. Integrating $X_2$ gives zero for every $m\ge0$.

For the mixed entry, choose a negative-half word of degree $7774$, with just two holes on slice zero. Multiply the ordered complements by the signs of the permutations adjoining the two missing coordinates in order. In the positive quadratic exponent $\lambda^TCD_m\lambda/2$ the ordered-pair coefficient is exactly the skew entry of $CD_m$ (the two summands cancel the factor $1/2$). Thus the mixed Berezin integral contracts the slice-zero skew block against the chosen two-slot tester, up to one common orientation sign. This assertion is polynomial at every field, also on singular backgrounds. The negative word is $\Theta G$ for a positive word $G$ by $\Theta^2=1$.

At fixed six spatial slices with positive pure gauge density, integrate the kernel against the six conditional temporal-link probabilities (each mixed weight divided by its $K$). Denote the resulting slice-zero block of $CD_m$ by $M_m(X,Y)$. The scalar mixed density is the pure gauge density above times the tester applied to $M_m(X,Y)$. On the open set with every $K>0$ this conditional kernel is continuous wherever the spatial factors are positive. Indeed the donor gap holds on the closed plaquette support; multiplying by the weights extends the bounded continuous integrand by zero, and compact integration preserves continuity. The block transforms with the gauge action on slice zero only.

## Two spatial histories with the same boundary

Use the fundamental angle distance $d(1,U)=\arccos(\operatorname{Tr} U/2)$. The [single bump](gauge_weight.md) is positive on the open ball of radius $2\arcsin(1/480)$. Two translates of that ball intersect in an open set exactly when their centers have distance less than $h_*=4\arcsin(1/480)$, by the triangle inequality and the geodesic midpoint. This is the exact positive support of $W_\beta$ for every finite $\beta\ge0$.

Each spatial link is homogeneous on its slice. In directions two and three take $\exp(-i x\sigma_1)$ and $\exp(-i x\sigma_2)$ respectively, where $\sigma_i$ are the Pauli matrices and $x=a=2\arctan(1/1024)$ on even slices, $x=a+\rho$ on odd ones. Direction one is the identity except on slice two, where its two choices are $\exp(\mp i a\sigma_3)$. Use $0<\rho<h_*$. For identity temporal links the mixed angles are $0,a$ or $\rho$, all strictly inside the collar. Spatial commutators of perpendicular axes with angles $x,y$ have chord $2|\sin x\sin y|$, strictly below $2\sin(h_*/2)$: $a<1/512$, $1/120<h_*<1/100$, $a+h_*<1/80$, and $\sin(h_*/2)>h_*/\pi>1/480$. All these histories have positive weights on open Haar neighborhoods. The two positive interiors have distinct spatial gauge orbits. At a basepoint a conjugation preserving both transverse period holonomies fixes both axes and is central. It cannot interchange the direction-one holonomies of angles $+6a$ and $-6a$.

Consider the limit $\rho\uparrow h_*$. For any supported temporal history, in each transverse direction the distance between the period holonomy on one slice and the conjugated period holonomy on the next is bounded by the sum of six mixed plaquette angles. This is the triangle inequality applied to the six successive edge replacements, with multiplication by the preceding and following transports preserving the distance. The angular distances from identity of the two holonomies are $6a,6(a+\rho)<\pi$. At the endpoint their mutual distance is at least $6h_*$ and the plaquette sum is at most $6h_*$. Equality forces the conjugating link at the basepoint to fix that axis: the cosine of the distance is
$$
 \cos(6a)\cos(6(a+h_*))+
 \sin(6a)\sin(6(a+h_*))\,u\cdot\operatorname{Ad}(V_t)u ,
$$
where $u$ is the given unit axis. Both sine factors are strictly positive. Apply this at every basepoint for both transverse axes. Each temporal link is central. Neighboring opposite signs would replace a mixed angle at most $h_*$ by its supplement, outside the collar; the sign is therefore constant on each time layer. All such center histories act as identity in the adjoint, with the original fermion seam unchanged.

Compactness now confines the positive supports to any neighborhood of these center histories for $\rho$ sufficiently near $h_*$: a contrary sequence would have a subsequential supported limit outside that neighborhood. The gap and continuity therefore give convergence of the normalized temporal average to the adjoint-identity temporal kernel for each pulse sign. Only the kernel is evaluated at $h_*$; the conditional normalizer there vanishes.

## Certified separation and invariant slice words

At the endpoint choose spatial Fourier momentum $(\pi,0,0)$. Homogeneity gives an invariant block of dimension $6\cdot4\cdot3=72$. For the donor mass-one Wilson matrix $A$, $D=(1+A(A^*A)^{-1/2})/2$. The [interval certificate](check_reflected_null_direction.py) includes both spatial transports in each direction, both time hops and the minus signs at the antiperiodic seam. The singular values of $A$ lie in $[1/\sqrt 2,13]$ by [the closed-collar gap](marked_locality.md). Starting at $A$, eight iterations of $X\mapsto(X+(X^*)^{-1})/2$ preserve its singular frames. The scalar iteration squares $(s-1)/(s+1)$, whose initial absolute value is at most $6/7$. The sum of the two half-polar errors is bounded by
$$
 \frac{2(6/7)^{256}}{1-(6/7)^{256}}<10^{-16}.
$$
For the difference (positive pulse minus negative pulse), the imaginary part of the iterated slice-zero entry in flattened spin/color row 0, column 2 lies strictly between $-3.059\cdot10^{-8}$ and $-3.057\cdot10^{-8}$ by complex-ball arithmetic. The exact block difference has norm greater than $10^{-8}$. Invertibility of the on-site $C$ transfers nonvanishing to $CD$. Fourier transformation is invertible, so the full same-slice skew matrices differ. The endpoint limit gives a common $\rho<h_*$ at which the two conditional skew matrices at $m=0$ differ. One may use the explicit common value $\rho=h_*-10^{-28}$ for every finite $\beta$. On each supported temporal history the two cylinder inequalities imply $\|\operatorname{Ad}(V_t)-1\|<2\cdot 10^3\sqrt{10^{-28}}$. The two-resolvent sign difference then bounds the full operator error per pulse by $(4\cdot10^3\sqrt{10^{-28}}+8\cdot10^{-28})/\sqrt2<3\cdot10^{-11}$. Compressing to the Fourier test vectors and averaging preserves that bound. The signed gap thus still exceeds $10^{-8}$. [Explicit collar estimate](reflected_pulse_geometry_review.md). At any mass their difference is exactly $(1-m)$ times this difference, since $D_m=m1+(1-m)D$.

Choose a complex linear tester on slice-zero skew matrices separating the two values, and a phase making the real difference strictly positive. At the specified slice, any site gauge stabilizer must commute at the basepoint with the two transverse period holonomies. It is central there, and spatial parallel transport makes it the same central element everywhere. It acts trivially on the adjoint coordinate space. Transport the tester over this compact orbit. Extend its components continuously to the full compact slice space by the Tietze extension theorem and average equivariantly over the compact site gauge group. This preserves its value on the orbit. Its signed complement contraction above gives an invariant top-minus-two slice insertion. Multiply it by the negative-slice top products on slices five and four.

Continuity and invariance now give disjoint interior orbit neighborhoods, a neighborhood of the common positive boundaries, and a neighborhood of the common negative history on which the real tested value for the first pulse exceeds that for the second by a fixed positive amount. Here the two interiors vary independently while all five other slices agree. The neighborhoods can be products of invariant slice neighborhoods because gauge transformations on different slices are independent. Choose $h_i,b$ with support in these neighborhoods and positive at the chosen orbits; multiply the negative word by a nonnegative invariant bump there. For each localized boundary and negative history, integrating the tested block against $W_+ f$ gives $b L_1L_2$ times the difference of its two $W_+h_i$-weighted means wherever $L_1L_2>0$. This difference has the strict selected sign. If either integral vanishes, the contribution vanishes. The remaining factor $W_+(Y)K(X_0,X_1)K(X_3,X_4)$ and both $L_i$ are positive on an open product neighborhood. Its Haar measure is positive. It follows that $\langle\Theta G F\rangle_m\ne0$ after division by the strictly positive $Z_m$.

By Hermiticity, the determinant of the two-word reflected Gram matrix is
$$
 \langle\Theta F F\rangle_m\langle\Theta G G\rangle_m
     -|\langle\Theta G F\rangle_m|^2
 =-|\langle\Theta G F\rangle_m|^2<0.
$$
A negative eigenvector gives a strictly negative quadratic form. For the algebraic time-word formulation, continuous invariant functions of several spatial slices are uniformly approximable by finite sums of products of single-slice invariant functions. Apply Stone–Weierstrass on the product of the compact slice quotients; the products separate points and are closed under conjugation. The two-hole tensor already depends on one slice only. At fixed volume the reflected form is continuous under this uniform coefficient approximation by the finite Berezin expansion and $Z_m>0$. Strict negativity persists in finite sums of the required slice words.

The earlier [four-word toron test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4adbef5838d473139cac57281bd9fad22ca637c9/n1/research/openai_november_reproduction_20261201/overlap/B02_PHYSICAL_FOUR_WORD_TORON_SCHUR.md) gives a positive semidefinite four-word matrix for $0\le m\le1$ on $2^4$, and a negative block for $m>1$. The present witness is at the physical bare mass zero. Its saturation of half the microscopic lattice supplies no fixed-degree continuum defect. [Primary-source scope, including Kikukawa–Usui and the November donor](review20_primary_source_scope.md).

Signed by OpenAI Codex.

# How much locality does a lift need?

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the zero-energy selected theory
of [Operators, Theorems 2–4](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
and [Sectors, Theorems 2–4](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md),
with all their analytic inputs. The argument uses the graded locality
estimate of [Curl (2)](../mass_gap_20261227/gap_curl_locality_dec27.md)
in a graph norm on the original space, before selecting a sector.
No spectral gap or lower bound for $\xi$ enters.

Let $Q$ be one fixed spin component, $\delta_Q=[Q,\cdot\}$ on
$\mathcal D_\infty=\bigcap_j D(H^j)$. All local operators in §§1–2
are on this domain and are compactly smeared in real space-time.
Use the seminorms
\[
             \|A\|_{k,m}=\|(1+H)^k A(1+H)^{-m}\| ,
\]
where for each integer $k\ge0$ we may take $m$ sufficiently large.
Denote by $z_B$ the compression of $B$ to invariant vectors and
by $\widehat z_B$ its central extension, in the notation of
Sectors (2). Denote spatial translation by a subscript $x$.

## 1. A spatial inverse for the differential

Suppose $B$ is even and there are odd local smears $D_i$ with
\[
        \partial_{x_i} B_x=\delta_Q (D_i)_x,\qquad i=1,2,3 .          \tag{1}
\]
Then for **any** nonempty open set of spatial directions there
exists an odd $G$ such that
\[
          B-\widehat z_B=\delta_Q G .                                \tag{2}
\]
It is a limit of local smears $G_R$ supported along those directions
out to distance $2R$, up to the original fixed supports. For each
$k$ some $m$ gives
\[
 \|G-G_R\|_{k,m}+
 \|\delta_Q G-\delta_Q G_R\|_{k,m}\le C_k R^{-1/2},\qquad R\ge1.       \tag{3}
\]
The estimates hold for the adjoints as well. In particular $G$
maps $\mathcal D_\infty$ to itself. We obtain an actual primitive
on this domain. The supports of the approximants grow.

**Proof.** For any odd compactly smeared field $A$, write
$A[g]=\int_{\mathbb R^3}g(x)A_x\,d^3x$. For smooth compact $g$,
\[
                    \|A[g]\|_{k,m}\le C_k\|g\|_2 .                  \tag{4}
\]
First take $k=0$. On $\psi\in\mathcal D_\infty$, bound the square
by the expectation of $\{A[g]^*,A[g]\}$. The anticommutator
integrand vanishes for $|x-y|>L$ with fixed $L$ by graded locality.
Inside this region the absolute matrix element of each term is
bounded by $C\|(1+H)^m\psi\|^2$ by the energy bound on $A,A^*$
and translation invariance of $H$. Integrating the product
$|g(x)g(y)|$ costs at most $|B_L|\|g\|_2^2$ by Cauchy–Schwarz
at each difference. For higher $k$ commute the powers of $1+H$
through the integral. The iterated commutators are time derivatives
of the original smear, still local with the same support bound.
Apply the first case with extra input powers. This also proves (4)
for finite sums and odd local polynomials. On $L^1\cap L^2$ the
extension agrees with ordinary weak integration by approximation.
The $L^1$ estimate alone suffices for any parity at short radii.

Choose $h$ smooth of integral one supported inside the prescribed
directions in $1<|x|<2$. Put $B_R=\int h(y)B_{Ry}\,d^3y$ and
\[
           G_R=-\sum_i\int_0^R ds\int y_i h(y)(D_i)_{sy}\,d^3 y .
\]
In this formula and below $B_R$ with a positive scalar subscript
is a spatial average. At zero radius it is $B$. Differentiating
the compact smear and using (1) gives
\[
                     \delta_Q G_R=B-B_R .                            \tag{5}
\]
For $s\ge1$ the translating kernel of the inner integral has
$L^2$ norm $s^{-3/2}\|y_i h\|_2$. Thus its integral beyond $R$
costs $2R^{-1/2}\|y_i h\|_2$ in (4). Near zero use its fixed
$L^1$ norm. The limit exists in every indicated graph norm with
an appropriate input power. Moving $Q$ through the limit costs
at most one extra power on either side since $Q$ commutes with
energy and $\|Q\psi\|\le C\|H^{1/2}\psi\|$. This proves (3).
By Sectors (3) the averages $B_R$ tend weakly on local vectors
to $\widehat z_B$, by dominated convergence. Equation (5) and the
graph convergence identify the limit on the common domain by graph
density. This proves (2). The adjoint argument uses $Q^*$ with the
corresponding graded sign. $\square$

The same proof of the bound on $B_R-\widehat z_B$ applies to
**every** even local smear. For each direction use the physical
supercharge anticommutators to write a translation as a finite sum
of double graded commutators. The inner ones are odd local smears.
The outer charges in this general estimate can be different.
For any odd local smear the average is already $O(R^{-3/2})$ by
(4), with zero central value.

## 2. A sharper bound in an energy interval

With $P_E=1_{[0,E]}(H)$ and $0<E\le1$, for any even local smear,
\[
 \begin{split}
  \|P_E(B_R-\widehat z_B)P_E\|&\le C\sqrt{E/R},\quad R\ge1,\\
  \|P_E(B-\widehat z_B)P_E\|&\le C E .                               \tag{6}
 \end{split}
\]
In the first line compress the tail in (3) **before** applying
each outer charge. Each costs $C\sqrt E$ on either side. For the
second choose a smooth spatial frequency cutoff
$\chi$ of compact support equal to one on the ball of radius three.
In the first line replace $h$ by its inverse Fourier transform with
integral one. This uses the proof above unchanged. For a Schwartz
profile the integrals and their derivatives at finite radii follow
by the fixed graph bounds and all spatial moments, (4) applies by
approximation, and the cluster limit uses $y\ne0$ almost everywhere.
At $R=1/E$, $P_E B_R P_E=P_E B P_E$ because $|\mathbf P|\le E$
on that band. In detail, the translated matrix elements between
band vectors are distributions in the momentum difference supported
in the closed ball of radius $2E$. Take $\chi$ equal to one on a
neighborhood of the ball of radius two. This proves (6).
The same cutoff and (4) bound odd compressions by $C E^{3/2}$.

A point field on an energy band can be treated by first using a
compact space-time smear with Fourier transform nonzero on the
transfer ball of the unit band. Multiply by a fixed smooth compact
inverse there. Its inverse Fourier transform is integrable, so
this costs a constant on the compressed operators and restores
the point field as an energy form. Use a smear of integral one to
restore its central value as well. This last step gives (6) for
the point compression, without a claim that an unsmeared point
operator acts on $\mathcal D_\infty$.

## 3. Application to the proposed lifts

Use the unreflected $q=\bar{\mathsf Q}_-$, or the reflected mirror
of all the statements at once. For the dimension-three chiral
field $S$ one may use the **specified currents** of
[Charge on a source (2)](charge-source.md) as $D_i$. Thus for a
compact space-time smear $f$,
\[
       S(f)=\widehat z_S\int f+\delta_Q G(f) .                        \tag{7}
\]
This equality acts on the original representation, including a
mixture of vacua. The smearing of any product below is in real
time in the operator algebra. It requires no Euclidean coincident
time-ordering prescription.

For the other fields assume also the local charge comparison
of [Physical Theorem 9](../overlap_quantum_supercharge_rigidity_20261229/physical.md)
and the two additional weight bounds of [Above four](above-four.md).
Then allowing graph-bounded primitives on the common domain,
**every closed local field through weight four** with compact smearing reduces
modulo $\delta_Q$ to its central value. Here is why the single
fixed component suffices.

* In the point-field complex modulo exact fields only the unit,
  $S$, the possible $X,Y$, and the possible $C_4,Z$ need be
  considered. These statements include all dimensions at the
  weights in question. Choose opposite-spin scalar closed lifts
  whenever a class survives, by compact averaging. Fields already
  exact in that complex have local primitives on smearing.
* A derivative of any one of the scalar lifts transforms as a
  doublet of the opposite spin. Its two possible weights are
  $n\pm1/2$. The table of Physical and the bound at $9/2$ give
  no doublet in final cohomology at either weight. Negative weights
  are empty by the ray bound. Translations commute with $q$, so
  each derivative has a local primitive. They can be taken in the
  union of finite cuts, without any infrared inverse. The identities
  continue to real time by Operators (8).
* For the even fields this proves (1) and (2). Their central
  values vanish at nonzero weight by Sectors Theorem 4(a).
  For the possible **odd** class $Y$, the corresponding $D_i$
  are even. Equation (5) still gives local approximations with an
  error $O(R^{-3/2})$ by (4) applied to the average of $Y$.
  The [null band argument](null-band.md) gives an actual
  graph-bounded primitive in this case by a different construction.
  No localization of that spectral primitive is used.


## 4. What multiplication sees at large distances

With the chiral relation $\widehat z_S^2=\xi\,1$ of
[Resolved powers](resolved-powers.md), the following restriction
of (7) is exact. On the algebra generated by the smeared $S$ and
the unit, allowing the above primitives and central operators in
the ambient complex, the image in cohomology is the algebra
generated by $\widehat z_S$. Indeed in each ordered product
replace factors successively using (7), moving $\delta_Q$ past
the preceding closed even fields. The products with $G$ act on
$\mathcal D_\infty$ by the estimates above. Any exact operator has
zero compression to invariant vectors since $Q,Q^*$ kill them.
Consequently no nonzero central polynomial is exact. In the
invariant ensemble the image has dimension two for $\xi\ne0$,
since $z_S$ has mean zero. For $\xi=0$ the normal central operator
$\widehat z_S$ is zero, so only the unit is in the image.

At nonzero $\xi$, choose $v^2=\xi$ and let
$P_\pm=(1\pm\widehat z_S/v)/2$. These are orthogonal central
projections, possibly grouping more than one sector each. For
$B=S(f)$ with $\int f=1$, (3) gives localized approximants
$(1\pm B_R/v)/2$ converging to them with rate $O(R^{-1/2})$
in the displayed graph norms. If $|v|>0$, (6) also gives
\[
       \|(P_E B P_E)^{-1}\|\le (|v|-C E)^{-1}
                  \quad\text{on }P_E\mathcal H
\]
whenever the denominator is positive. Indeed the central operator
on that band has inverse norm $1/|v|$. This is independent of the
size of any sector gap.

For a fixed number of factors, take averages of any even local
smears over independently chosen spatial directions as in §1,
including adjoints of the mass field. Their product differs from
the product of their central values by $O(R^{-1/2})$ in each
output graph norm with enough input powers. Telescope one factor
at a time and use the uniform bounds for all the others. In a
vacuum expectation the error is $O(R^{-1})$: terms with exactly
one fluctuation vanish by compression to invariant vectors, and
each of the other nonconstant terms has at least two factors
$O(R^{-1/2})$. No separation of the averaging cones is required.
This applies to mixed chiral and antichiral moments, even though
the mixed local correlation functions are not position independent.

The point-field cohomology in the question uses **strictly local**
primitives. The extension in (2) differs from it already on the
vacuum-independent observable $S$ if $\xi=0$. Hence a proof
restricted to these spatial primitives would miss precisely a
locality requirement of the instanton problem.

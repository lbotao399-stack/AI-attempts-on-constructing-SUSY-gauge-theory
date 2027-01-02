> **Archived draft, 2 January 2027.** Physical conclusions and self-assessments are withdrawn pending verification. See the [scope audit](AUDIT.md) before using this note.

# The first normalized lowering in the physical complex

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work on the massless four-AP selection
of [Common domain](common-domain.md), with the supercharge normalized
by translations there. We use the increasing-history mass units of
[Pure chiral mass](pure-chiral.md). Use the reflected names of
[Filtered charge §3](filtered-charge.md), so the mass $S$ has
bare centered integer $-2$, the current has integer $-1$, and
$q$ kills $S$. The mirror version has all signs of **index**
reversed. At zero angle reflection gives the same $\xi>0$
by [Magnetic transfer (9)](magnetic-transfer.md). In the
formula for this orientation interchange the two nullities
in Pure chiral mass (7).

Our answer in a specified normalization of the source is
\[
 \begin{split}
        \mu(S,S)-q x_{\rm phys}&=+\xi\,1,\\
                d_1[Y_{\rm sec}]&=-\xi[X],\qquad
                          (10,5)\longrightarrow(6,2).               \tag{1}
 \end{split}
\]
Here $d_1$ is induced by the first **lowering** of the
physical charge on diagonal cohomology. It is unrelated
to the numbering of perturbative loop coefficients.
The source normalization can also be fixed without any
lowering measurement, by (9) below. The number in (1)
is the signed, vacuum-divided integral in the chosen
lattice field units. In particular the coefficient divided
by the measured separated square is exactly $-1$ in the
second equation. No value in an independently chosen
instanton measure convention is implied.

## 1. A common subtraction with the prescribed cubic

We first verify the link to the specified cubic of
[Square source §1](square-source.md). Its normalization
uses the supplied $\delta x_2=S_0^2$ in that basis,
with $S_0$ the free symbol. We do not need to compute
a perturbative supercharge or identify a subleading
perturbative coefficient. Use reference units $a_0=1$.
For an interior level $j$ put $M=M_{0,j}$, and use
the equivariant $K_j$ of Filtered charge, including
the fixed charge normalization in the unit conversions
of the columns. Put
\[
 d_j=\gamma_j K_j^{-1}qK_j,\quad |\gamma_j|=M^{-1/2},
 \quad T_j=\pi_j d_j i_j,\quad
 K_j^{-1}S=f_j i_j S_0,\qquad T_j x_2=\tau_j S_0^2 .
                                                                    \tag{2}
\]
The contraction $(i_j,\pi_j,h_j)$ is Filtered charge (4)
on the centered space. The phase of $\gamma_j$ is the one
used to identify the leading differential. If changing the
overall current units multiply $d_j$ and the normalized
columns together, and divide the homotopy by the same
factor.

These two one-dimensional readings are exact. In
the scalar mass block through three the closed line
is unique by Pure chiral mass §3 and $i_j S_0$
is closed by the grade restriction. In the reduced
complex $x_2$ has $(N,r)=(4,3)$, so only $(4,4)$
and a number could occur in (2). The number is
removed by centering. Four positive jets of total
order four have only one scalar invariant at this
weight as in Square source §1. By Filtered charge
(3) and [Two scales (7)](two-scales.md),
\[
     |f_j|=M^{-1+o(1)},\qquad \tau_j/s_j\to1,\qquad
     \tau_j\to0,\qquad |\tau_j|^{-1}=M^{o(1)}.                      \tag{3}
\]
Here $s_j$ uses the same current units. The last
bound follows from $|\alpha_j|=M^{o(1)}$ and
$\alpha_j/s_j\to0$. In particular the physical
current reading on the cubic is nonzero eventually.
It can be read by separated shells using ordinary
field detectors independently of the square.
Take the two unit profiles with disjoint supports
and sufficiently many vanishing higher moments
of Two scales §§2–3. Use their normalized shapes
at scale $M^{-1}$ on $S$, integrated against the
center profile $g$. Average about the center over
the opposite spin and the weight circle. Denote
this separated product by $P_j(g)$. Write
$b_j=M^4 f_j^2$. On any fixed separated exterior
$W$ there is a vector $v_j$ through six, of weight
$n=0$, opposite spin zero and character zero, with
\[
 \omega(P_j(g)W)=\xi\left(\int g\right)\omega(W)
       +b_j\omega((K_j v_j)(g)W)+O_{g,W}(M^{-9/10}),
          \qquad v_j\longrightarrow S_0^2.                         \tag{4}
\]
Here and below $K_j$ denotes the **centered** lift.
To check (4), the product of Two scales §3 has
one $M^4$ for the center integral, so the two
unit-mass conversions give the factor
$(M^4 f_j)^2/M^4$. Its error in (5) there at six
is $O(M^{-3+1/40})$ before this factor. The limit
of the coefficient is the free product since there
is no same-chirality contraction and all four
letters already have dimension six. For projection
of the coefficient one can use the rotation argument
of [Nested estimates §4](nested-estimates.md)
on the smoothed pair. Indeed the fixed rotation
shell acts around the center at each $z$ before
center integration. Equivalently apply the point
extraction there about $z$ on the bounded separated
shape supports and integrate. Both extractions
give the same physical vector within $O(M^{-9/10})$
by a left inverse on fixed tests, also after
centering. The identity has zero spin action and
drops out of the centered comparison. Projecting
the physical coefficient thus gives (4) by
equivariance of $K_j$ and the scalar free limit.
Only local spin was used.

Project $K_j v_j$ onto $\ker q$ along a fixed
complement in this physical block, obtaining
$K_j v_j'$. Applying (4) with varied exteriors
and moving $q$ across uses the Ward relation and
$qS=0$. Hence
$\|qK_j v_j\|\le C |b_j|^{-1} M^{-9/10}$
by finitely many tests through $13/2$. Invert
first on the fixed complement, then use
$\|K_j^{-1}\|\le M^{2+o(1)}$ on the outputs
through six. Thus
\[
       v_j'-v_j=O(M^{-9/10+o(1)}),\qquad
       \pi_j v_j'=p_j S_0^2,\qquad p_j\to1.
\]
The projection uses the same block as in (2)
since $n=0$ and the upper $\beta$ is six.
Set
\[
       x_j=b_j\gamma_j K_j
              \left(\frac{p_j}{\tau_j}i_j x_2+h_j v_j'\right).
                                                                    \tag{5}
\]
The projection to the reduced symbol is exactly
$b_j\gamma_j p_j x_2/\tau_j$ before changing
back by $K_j$. After division by that coefficient
the full moving vector tends to $x_2$, by (3)
and boundedness of $h_j$. In particular no
independent power of a running coupling is
inserted into the cubic. The contraction identity
and $d_jv_j'=0$ give $qx_j=b_jK_jv_j'$. Combining
with (4) gives
\[
   \omega\big((P_j(g)-(qx_j)(g))W\big)
      =\xi\left(\int g\right)\omega(W)+O_{g,W}(M^{-9/10}).          \tag{6}
\]
This is a local comparison with arbitrary exterior
fields. All limits at fixed $j$ precede $j\to\infty$.
Neither $P_j$ nor $x_j$ needs to have a separate
limit as an unsubtracted field.

## 2. Regulated variation and the scalar part

To match the precise product of [Common product](common-product.md),
take $x_{\rm phys}$ by a fixed right inverse on the
centered field $\mu(S,S)-\xi 1$ as in Magnetic transfer
§5, with the weight, character and opposite spin
projections of (2). The inverse exists on this
input by (8) there, since $q\mu(S,S)=0$. Use the
same local subtraction
\[
           q(x_j-x_{\rm phys})
\]
on both sides of the comparison between $P_j$ and
$q x_j$. It has zero vacuum mean. By (6) the
resulting product tends to the chosen $\mu(S,S)$
on every separated word and the resulting variation
is $q x_{\rm phys}$. This gives a prescription for
the counterterm on the primitive as well. It does
not require equality of two unsubtracted products.
A change of the fixed right inverse adds only a
closed field to $x_{\rm phys}$.

For the microscopic evaluation at each $j$ keep
the physical linear coefficients frozen, including
the second term in (5). Let $A$ be its odd
bare polynomial smeared on $g$, $B$ the exterior
and $J$ the actual normalized lattice shell on a
plateau about $A$. Use [Ward (1)–(3)](ward-density.md)
with the same $\eta$, $V=v\cdot X+w\cdot d$
and with $\mathscr R_k=V\rho_k+J\rho_k$. Explicitly,
in the conventions of that note,
\[
 \begin{aligned}
  \int J\rho_k AB&=\int\big\{\rho_k(VA)B
                            -\rho_k A(VB)+\mathscr R_k AB\big\},\\
  \mathscr R_k&=e^{E}\left[
          v\cdot XG_k+G_k\left(J+w^TCD\lambda
             +\tfrac12\sum_{e,a}v_{e,a}\lambda^TC(X_{e,a}D)\lambda
                     \right)\right] .                              \tag{7}
 \end{aligned}
\]
In (7) only, $X_{e,a}$ denotes the invariant link
derivative, $E=\lambda^T CD\lambda/2$ and $G_k$
contains the full gauge density, indicator and
common division. Thus $VA$ acts also on every
transport and on the subtracted polynomial. The
last two terms in parentheses differentiate the
fermionic density. The gauge derivative includes
the collar. The divergence of $V$ in Haar and
Berezin measure vanishes by antisymmetry in the
link indices and independence of $w$ from $\lambda$.
All the products in (7) are evaluated in the
original polynomial integral. For centered slots
the contact and inverse contact exponentials of
[Signed charge §1](signed-charge.md) apply to the
whole word before projecting an index. They include
the double deletion if two arguments participate.
None of these terms is divided by a sector vacuum.

Equation (7) accounts for the sum prior to any
separation of collective coordinates. The gauge
manifold is compact and the weighted polynomial
has smooth zero extension inside the spectral
collar. The derivative of the locally constant
index therefore adds no distribution there.
Configurations with extra zero modes belong to
the same integral. If an auxiliary partition of
unity in a size or position coordinate is introduced,
the terms from varying its factors sum to
$V1=0$, including a complementary patch for
the ends. Discarding that patch need not give
zero. No identification with separate face
terms of a continuum moduli integral is used.
Likewise (7) uses the original fields and needs
no separate antifield integration. It supplies
the sum in the lattice prescription. Replacing
$J$ by just the first variation $V$ would lose
$\mathscr R_k$.

For a unit-mass radial center test and radial
plateau, take $B=1$. At each regulator the
zero-angle value of (7) summed over $k$ has
exactly the form of [Cubic sector (2),(4)](cubic-sector.md)
\[
          B_0+c_T\left(g_{\rm bare}^2 s_g D_T+E_T\right).           \tag{8}
\]
Here $s_g$ is the unweighted sum of the center
profile, $D_T$ the signed quartic minus its
symmetric-difference correction, $E_T$ the
density defect on the invariant differentiated
cubic in that reference, and $c_T$ its coefficient
in the joint current-parameter and interior
projection. To see applicability, at most three
letters fit through $11/2$. The lift of the
charge-one interior in (5) has centered integer
$+1$ or $-3$. The shell has $-1$ and is separated.
Thus $B_0$ is the ordinary sector and the other
reading has $k=-1$. The finite signed rotation
projection used in Cubic sector leaves precisely
its one differentiated cubic in this last
reading. It is a projection of the vacuum
experiment only. For an arbitrary $B$ use (7)
with the actual stencils. The translation used to
evaluate $D_T$ is on the local quartic alone.

For fixed $j$ the normalized **sum** in (8) tends
to zero by the physical shell equality and vacuum
Ward identity. This conclusion uses both regulator
limits and no exchange of a limit with subtraction
of divergent sector terms. The vacuum of the
separated product uses just $k=-1$ by Pure chiral
mass §4. More precisely, use [Angle transport (1)–(3)](angle-transport.md)
with $c(S)=-2,\ c(x_j)=-3,\ c(J)=-1$. The $-3$
piece of $x_j$ gets no change and the $+1$ piece
gets $z^{-4}$. Thus (8) as a whole, including
$B_0$, gets $t=z^{-4}$. The product receives
exactly the same factor. This verifies the
unit-angle coefficient of the difference:
\[
       [t]\,(\nu_{\rm prod}(t)-\nu_Q(t))\Lambda^6
           =\xi
\]
where the notation denotes the two scalar
remainders in these units with the same local
subtraction and the instanton weight included.
Equivalently the remainders relative to the
common centered square plus $t b\,1$ are
$t(\xi-b)$ and $-t b$. In the separated product
convention $b=\xi$ the charge column therefore
has unit term $-t\xi$. This computation neither
sets $B_0$ to zero separately nor treats the
bare cubic alone as the renormalized source.

## 3. The rank and a second specification of the source

Fix a nonzero vector $[X]$ on the line $(6,2)$,
for instance by orthogonal complement to the incoming
image in the kernel with a fixed finite set of
separating rows, as in [Four products §1](four-products.md).
Lift to a closed field $X$ of dimension seven.
Indeed the possible lower target at $(2,-1)$
is absent after cancellation, and the contracted
pairs lift by Filtered charge (4). Put $L=\mu(S,-)$.
The closed $LX$ has weight two, character zero
and upper $\beta=12$, so $N\le8$ after cancellation.
There is no diagonal class with these labels by
Two scales §4 and the supplied rank table. Descend
the finite filtration to choose $w$ with $qw=LX$
and dimension at most $19/2$.

Take the filtered associator on $S,S,X$ from
Common product §§3–4, with sign
$qA=\mu(\mu(S,S),X)-L^2 X$. Then
\[
        Y_{\rm sec}=\mu(x_{\rm phys},X)-Lw-A
\]
has dimension at most $25/2$, weight $5/2$ and
character $-5$ modulo four. Applying $q$ gives
$\mu(\mu(S,S)-\xi 1,X)-L^2X-qA=-\xi X$
exactly. The unit acts literally. The upper
$\beta$ is fifteen. At its top the source is
closed on the diagonal. If that class vanished,
subtract a boundary on the same cut. In reduced
coordinates the next possible source would have
$N\le6$ by the weight and character, whereas
$X$ is not a diagonal boundary at $N=6$. This
contradicts $\xi>0$. Thus (1) is the actual
rank-one first differential. The sign is the
minus from subtracting $q x_{\rm phys}$ from
the product. In the angular convention of §2,
(3) of Angle transport on the lifts $-5,-2$
gives the coefficient $-t\xi$. This calculation
uses the first lowering on diagonal cohomology,
before allowing its incoming or outgoing pairs
to be eliminated. Changing $w$, the associator
or the primitive leaves the top class unchanged,
since their difference is closed on the full cut
and this first differential is injective.

Here is an independent prescription to specify
that same class using only the top operations.
It is useful when either a detector or a separately
normalized polynomial has already fixed the units
of the odd line. Let $q_0$ denote the diagonal
charge and $p_i$ the two holomorphic translations.
On the line of $Y$ set
\[
        \mathcal T[Y]=[p_1 y_2-p_2 y_1],\qquad
                         q_0 y_i=p_i Y .
\]
This is well defined since the intervening
charges have $N=11$ and no classes. It is
nonzero by [Translation obstruction §§1–2](translation-obstruction.md).
For clarity the hypotheses of that comparison
can be obtained directly here, independently
of a current for continuous axial rotations.

* Use $K_j$ as the moving frame and the rescaled
  translations $M^{-1}K_j^{-1}p_iK_j$ of Two
  scales §3. They have the free limits on each
  top quotient. After the free pairs, the limits
  (7)–(8) of Two scales are on the **full**
  filtered lists. In particular the columns
  $V_j(G)-(\alpha_j/s_j)z_G$ of
  [Three readings (1)](three-readings.md) have
  $T_j$-images $o(|\alpha_j|)$, since the two
  leading terms are the same $\delta z_G$.
  The other image columns divided by their own
  factors $s_j,\alpha_j$ tend to the independent
  targets in that basis. Dividing the entire
  differential by $\alpha_j$, the inverses on
  free and first pairs tend to zero, the list
  inverse tends to the specified partial inverse.
  This is (3) of Translation obstruction. No
  assertion about the separate index-density
  measurement in Three readings is used.
* The supplied translation test of that note
  then gives the nonzero matrix on the top
  symbol via its two-coordinate annihilator.
  This test only uses the calibrated inverse
  just described and the existing restriction
  and list data. It identifies an isomorphism
  of the two physical lines, without an assertion
  about a multiplication table under an arbitrary
  linear change of basis.
Use exterior generators $\theta_i$ as in
[Translation square §§1–3](translation-square.md)
and put $\Theta=\theta_1\theta_2$ to avoid
confusion with the angular $t$. Take fixed
units also for $C=C_4$ and $Z$. On the **top**
complex of $\mathcal D=q+\theta_i p_i$ let $k,l$
be the coefficients of $\Theta X,\Theta C$
in $\widehat S\,\widehat S,\widehat S\,\widehat X$,
respectively. The two-higher-cut lift and
uniqueness check in Translation square §2
uses only the grades through ten. In detail,
the positive-degree lift residuals for $S,X$
are at $(N,n)=(3,1/2),(4,3/2),(7,5/2),(8,7/2)$.
Their classes vanish, and the ambiguity of the
lifts at positive degree is exact. The two product
primitive equations have no ambiguity in degree
one since a doublet has no cohomology there.
The degree-zero primitive ambiguities at $(4,1/2)$
and $(8,5/2)$ vanish as well. The only
degree-zero correction on the full product
equations is $\xi 1$ on the square. Its value
does not enter the top calculations. Define
$p,u$ by $[X]^2=p[Z]$ and $[S][C]=u[Z]$ on
ordinary diagonal cohomology. Then
\[
 \boxed{\displaystyle
 [Y_{\rm sec}]=\mathcal T^{-1}\big((lu-kp)[Z]\big),\qquad
     d_1[Y]=-\xi\,\frac{d}{lu-kp}\,[X]\quad
                     \text{if }\mathcal T[Y]=d[Z].}                 \tag{9}
\]
Indeed choose $\widehat x,\widehat w$ with
$\mathcal D\widehat x=\widehat S^2-\xi 1-\Theta k X$
and $\mathcal D\widehat w=\widehat S\,\widehat X-\Theta l C$.
The same cuts suffice on the full complex, as
in the table of Translation square §2. Use the
$\mathcal D$-associator of Common product §4
on these closed inputs. The resulting extension
$\widehat Y$ of the secondary construction satisfies
\[
 \mathcal D\widehat Y
       =-\xi\widehat X+\Theta(l\,\mu(S,C)-k\,\mu(X,X)).
\]
On taking the top through $N=12$ of the degree-two
coefficient the correction from $-\xi\widehat X$
has strictly lower weight in the dimension filtration.
The remaining left side modulo boundaries is
$\mathcal T[Y_{\rm sec}]$, since the degree-one
equation likewise loses its lower correction.
This proves the first identity. In particular
$lu-kp\ne0$ by the rank just proved and invertibility
of $\mathcal T$. Linearity gives the second identity.
All quantities specifying the first source in (9)
are diagonal charge, translation and product
measurements. None uses the value of any lowering
or even the sign of $\xi$ to **define** a matrix.

This gives the first physical pair and its
normalization by (1), also for the reflected
orientation. Its two partners no longer
contribute to local cohomology. The derivation
relation of Common product (5) now gives
$d_1[Y_{\rm sec}X]=-\xi p[Z]$ with that same
normalization. Nonvanishing of $lu-kp$ alone
does not decide $p$. The two weight-four
arrows require additional information.

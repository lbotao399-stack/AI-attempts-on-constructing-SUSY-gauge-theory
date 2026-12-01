# Native finite-slice composition and the signed determinant gate

Use the original canonical Gauss-physical transfer $T=Y$ (or conjugate
*every* mark to the kinetic representation), $Z=\operatorname{Tr}T^N$,
and $\omega(B)=Z^{-1}\operatorname{Tr}(T^N B)$. No absolute Pfaffian
or different partition is used. This extends the one-slice branch to a
finite ordered word of genuine canonical marks; local multiplication may
be Fock-matrix-valued.

## Exact ordered composition

At a fixed time, fuse all factors touching the same auxiliary pivot
before repairing. Keep the order of the matrices in the fused mark.
For a triangular pivot family within that slice, use the backward
repair of MULTIPIVOT_AFFINE_CONTACT_RESTORATION. For example, denote
the full conditional expectation of this fused slice mark by $M_i(s)$
and its repaired hybrid by $\widehat M_i(s)$. The equality
$M_i(s)=\widehat M_i(s)$ is operator equality in that canonical
slice, pointwise in the unchanged original field. Therefore, for
ordered positive time gaps $a_i$ summing to $N$,
\[
 {\cal L}(M_1,\dots,M_k)=Z^{-1}
   \operatorname{Tr}\bigl(M_1T^{a_1}M_2T^{a_2}\cdots M_kT^{a_k}\bigr)
 ={\cal L}(\widehat M_1,\dots,\widehat M_k).
\]
This holds at every common value of the two sources. Differentiating
includes the on-slice mixed contact and both orders of assigning the
two first derivatives to distinct slices. An auxiliary pivot or
predictor fed by a previous time's auxiliary output need not be a
one-slice mark. The assertion applies to actual finite tensor sums of
such words if a separate ordered representation is proved; the
scalar telescoping identity on frozen histories alone is not that
representation.

## Thermal heat budget for an unrepaired word

Split each gap as $a_i=r_i+h_i+\ell_{i+1}$, all lengths nonnegative,
cyclically on $i$, and let $u_i=\ell_i+r_i\le N/2$. Define
$p_i=N/u_i$ for $u_i>0$ and define
\[
 A_p(B)=\omega[(BB^\dagger)^{p/2}]^{1/p},
 \qquad D_p(B)=\omega[(B^\dagger B)^{p/2}]^{1/p},
 \qquad
 b_i(B)=A_{p_i}(B)^{\ell_i/u_i} D_{p_i}(B)^{r_i/u_i}.
\]
For $u_i=0$ use $b_i(B)=\|B\|$; factors with zero exponent
are omitted. Then the normalized signed pairing satisfies
\[
 |{\cal L}(B_1,\dots,B_k)|\le \prod_i b_i(B_i).                 \tag{1}
\]
Indeed, for $p\ge2$, the trace Araki--Lieb--Thirring inequality
gives
\[
 \|T^{u}B\|_p^p\le \operatorname{Tr}T^{up}(BB^\dagger)^{p/2},
 \qquad
 \|BT^{u}\|_p^p\le \operatorname{Tr}T^{up}(B^\dagger B)^{p/2}.
\]
Interpolate the analytic strip $T^{uz} B T^{u(1-z)}$ in $S_p$.
Imaginary powers are unitaries on the positive spectral subspace;
zero eigenvalues may be handled by regularization or restriction
before the argument. This gives
$\|T^{\ell_i} B_i T^{r_i}\|_{p_i}\le Z^{1/p_i} b_i(B_i)$.
Plain Schatten Hölder for the ordered factors and each unused
$T^{h_i}$ completes the proof: the sum of reciprocal exponents
is exactly one, and the only partition power is $Z^1$. One can
first use finite spectral cutoffs. For bounded marks strong
convergence and the trace-class weight ensure convergence of the
bounded quadratic moment powers; the ordered normalized traces
converge by Hölder. This is not a grant of same-slice moments to
unbounded physical currents which are presently only slab-controlled.

For a genuine multiplication residual supported on canonical
event $E_i$ with sup norm $e_i$, $b_i\le e_i\,\omega(1_{E_i})^{u_i/N}$. For a more general pointwise good
bound $e_i^0$ and global bound $e_i^1$, one may use
\[
 b_i\le\big[(e_i^0)^{p_i}+(e_i^1)^{p_i}\omega(1_{E_i})\big]^{1/p_i}.
\]
This is useful when discarding a forced branch or where residuals
vary across native fields. It also applies to the bound in the
one-slice note on any mixed source coefficient. No independence
of different native bad events is invoked. Choosing the entire
nearby heat budget for one residual or two high-cost current
marks can be strictly better than replacing every factor by its
operator norm. When two chosen marks are the only active
insertions they can each take $u_i=N/2$ by splitting both arcs
in half; (1) then recovers the one-slice two-mark bound with
orientation-sensitive quadratic moments.

## An actual finite-slice scalar application

Let \(C_i=\chi_1(P_i)\) be the adjoint plaquette character in each
selected canonical slice, possibly with different bounded spatial
positions. Put \(D_i=3-C_i\). Then \(0\le D_i\le4\) and the
physical mean plaquette estimate used in the one-slice note gives
\(\omega(D_i)\le C/\beta\) along its stated vanishing-mass trajectory.
An exact product expansion about \(C_i=3\) has one contribution
for each subset of residuals \(D_i\). A singleton is just
\(\omega(D_i)\) after collapsing the identity insertions. In any
term with at least two active residuals, collapse the gaps between
active slots, then split every remaining gap in half. This allocates
all \(N\) heat units, \(u_i\le N/2\), so by (1) and
\(D_i^{p_i}\le 4^{p_i-1}D_i\) the error of **each** term is
\(O_k(\beta^{-1})\), uniformly in the time locations. The exponent
one comes from \(\sum 1/p_i=1\), with no independence premise.
Thus for fixed \(k\) the exact normalized coefficient is
\({\cal L}(C_1,\ldots,C_k)=3^k+O_k(\beta^{-1})\).

In particular, contract both source derivatives on a single
mark as in the native one-slice note. For one
mixed differentiated plaquette and \(k-1\) undifferentiated
terminal plaquettes, the actual source coefficient is
\(-2\prod_i a_1(\kappa_i){\cal L}(C_1,\ldots,C_k)\), hence
\(-2\cdot3^k+O_k(\beta^{-1}+\sum_i\kappa_i^{-1})\). The equality
keeps both normalized source derivatives and the physical arbitrary
slice separations. It certifies a true signed scalar, not the gluino
current; all source variations here are auxiliary, not action
derivatives. Two independent first derivatives on distinct slices
are not claimed to have this value.

## Complete signed Ward scale

Represent a determinant entry on each original history as a finite
sum of such words, retaining its original signed coefficient,
normalization, both arcs and source derivatives. Between the full
word and an unrepaired word use ordinary ordered telescoping:
each term has exactly one changed factor and all its unchanged
neighbors in their original order. For $\partial_{12}$, carry
the differentiation through this exact telescoping identity before
bounding (1); each source chooses a factor on either side of the
residual or the residual itself. In the presence of several
finite expansions sum absolute **errors of the words**, not
absolute path weights. The resulting entry bound is denoted
$d_\alpha$, for each normalized entry used below.

For the two complete independent histories and a two-by-two signed
difference $W=L_{11}L_{22}-L_{12}L_{21}$, use $Z^2$ through
the tensor trace, or separate the two traces term by term when
they factor. Write $L^0$ for the actual signed proxy, evaluated
with the same transfer and partition. If the nonresidual factors
are certified $|L^0_{ij}|\le b_{ij}$, the difference obeys
\[
 E_W=d_{11}b_{22}+d_{22}b_{11}+d_{11}d_{22}
       +d_{12}b_{21}+d_{21}b_{12}+d_{12}d_{21},
 \qquad |W-W^0|\le E_W.                                     \tag{2}
\]
In particular, a rigorous independent signed proxy floor
$|W^0|\ge w^0>E_W$ certifies $|W|\ge w^0-E_W$; it is not
necessary to *assume* an independent estimate on the full
unapproximated determinant. The proxy floor still requires both
original signed integrated entries/products, not comparison with
a bare-reference determinant or lower bounds on the products
separately. Apply the same analysis to the original numerator
$P$, with error bound $E_P$. On any same original admissible
mass sequence where this floor holds,
\[
 N|P/W| \le N\frac{|P^0|+E_P}{w^0-E_W}.
\]
Alternatively, uniform $E_P$ strictly smaller than opposite
signed endpoint margins of $P^0$ transfers its sign bracket
to $P$; the determinant floor is required on the possible-zero
region, not just at the endpoints. This is a quantitative gate
for substituting finite local marks into actual ordered current
pairings, not a proof that existing finite-range probes are
the physical current or that a proxy has a signed floor.

### Why abstract heat and branch prevalence cannot supply the floor

Take two-level $T=\operatorname{diag}(1,1/2)$ and mark $D$
the projection onto the second level. In a commuting ordered word
where every marked factor is $D$, the normalized pairing is
exactly $\omega(D)=2^{-N}/(1+2^{-N})$, regardless of how many
well-separated appearances there are. Thus branch probabilities
cannot be multiplied independently; if the heat allocation exhausts
the clock, (1) attains this bound exactly. More importantly two
complete histories with all four entries initially equal to one
give $W^0=0$, and a signed perturbation to $L_{11}$ of either
sign makes $W$ correspondingly positive or negative. Even
using normalized positive traces and independently nonzero
entries does not prove a signed determinant floor. Neither fixture
asserts anything about the actual sign of the Wilson–Majorana
current.

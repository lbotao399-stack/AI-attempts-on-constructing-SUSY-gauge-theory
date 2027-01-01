# An axial Ward equation for all lowering entries at once

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the massless adjoint overlap selection
of [First](../overlap_adjoint_20261205/reduced_differential_20261228/First.md),
including its analytic hypotheses, with the same common field
comparison, zero energy and all four spin signs negative. We use the
unreflected charge $q=\bar{\mathsf Q}_-$ to fix signs. The mirror uses
the negative of the axial flux below. Work on centered fields, adding
back the unit with $q1=0$.

We isolate a linear equation with a uniformly bounded inverse for
the nonperturbative blocks on any **fixed** cut. Its free limiting
diagonal on the $s$-th lowering block is $4s$, independently of
the weight or the number of basis vectors. Its right side is given
by physical correlation functions. This is a reduction to measured
coefficients. It does not supply their values. In particular an
asymptotically small term on that side can carry the entire lifting.

## 1. Axial and trace insertions

Use units $a_0=1$ and an interior spacing $a_l=M^{-1}$. Keep $l$
fixed until after both regulator limits. Choose a radial cutoff
$\chi$ equal to one on a ball around the origin and zero outside
a larger ball. In coordinates scaled by $M$ put a smooth input
inside the first ball and all exterior probes outside the larger one.
Use the following insertions on the intervening annulus, with
$\chi_l(x)=\chi(Mx)$:
\[
 \begin{split}
  \mathcal A &=R_\mu(\partial_\mu\chi_l),\\
  \mathcal K &=(\bar J_{\mu-}+qR_\mu)(\partial_\mu\chi_l).
 \end{split}
\]
Here $qR_\mu$ denotes the variation of the **one local field**. In
spin coordinates the density of $\mathcal K$ is
\[
                 \tfrac43\bar r\,\epsilon_{-\dot\beta}\Lambda_\beta
\]
by [Algebra (17)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
Thus it can be inserted as the trace component, independently of
the unknown action on the interior. Write $\mathcal J$ for the
supercurrent flux. On interior fields the identity is
\[
           \mathcal J=\mathcal K-[q,\mathcal A] .                    \tag{1}
\]
In this equation the commutator means variation of a word minus
the insertion on its varied input. This is the separated Ward
identity, with no conservation assumption about $R$. For the mirror
$q=\mathsf Q_-$ use $\mathcal A=-R_\mu(\partial_\mu\chi_l)$ and
$\mathcal K$ from the trace term in the undotted equation of (17).
In both conventions the surviving ghost carries charge $+1$ under
the signed free axial action.

Take the full physical complex $V$ through $\beta\le3L/2$ with
$\beta=w+n$, where $n$ is now the right weight. Its normalized
coordinates are those of First §2, so
$d=u_l M^{-1/2}I_l^{-1} q I_l$ tends to the free differential
and $|u_l|=1$. Denote $u_l M^{-1/2}$ by $\gamma$. Let $j$ insert
these coordinates with smearing in the small ball. For the moment
allow several copies with different smearings as a single column.
In each copy use the same smearing for every field of $V$, so
$\gamma q j=jd$. Write $P$ for a left inverse read by exterior
words, $Pj=1$. Define ordinary matrices
\[
 \begin{aligned}
 F &= P\mathcal A j,\qquad K=P\,\gamma\mathcal K j,\\
 B &=(1-jP)\mathcal A j,\qquad
 E=P\,\gamma q B .
 \end{aligned}                                                       \tag{2}
\]
Products inside $P$ are actual separated insertions. A numerical
coefficient such as $F$ is held constant under the charge. When
an exterior test is applied to $qB$, move $q$ to the exterior by
the Ward identity **with** the input parity sign. In particular
the subtraction in $B$ uses ordinary fields tested against the
varied exterior. The residual is not declared null just because
$PB=0$. Projecting (1) gives exactly
\[
                  d+dF-Fd=K-E .                                      \tag{3}
\]
Indeed $P\gamma q\mathcal A j=dF+E$ and $P\mathcal A jd=Fd$.
Equations (1)–(3) do not commute the projection with $q$.

## 2. Probes with a controlled free limit

One can choose $P$ so that in the normalized coordinates
\[
                   F\longrightarrow F^0                              \tag{4}
\]
where $F^0$ is integer axial charge on free field monomials. The
matrices used here include all input grades on the finite cut.
In particular $F$ need not be triangular.

For a proof take a finite list of free separated pairings detecting
the finite free quotient, with the field to be detected in the small
ball. The annulus can be chosen with a fixed positive margin.
Indeed the free point correlators are real analytic at distinct
points by the explicit free propagators and Wick products. If
every such pairing in these open sets vanishes, analytic continuation
on the connected distinct-point configuration spaces and smearing
give a free null vector. Allow a separate input profile for each
row, and allow the empty exterior. This uses the finite-coordinate
separation of [Symmetry §8](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
Take an invertible square list. At scale $l$ use the corresponding
thin fields with these profiles on $Mx$ and invert the ordinary
matrix. Its inverse is uniformly bounded at large $l$ by convergence
of the separated words. The left inverse acts on the whole list
of copies by using the specified profile in each row, also when
taking the residual in (2).

In the shell pairing the normalized density is $M I_l^{-1}R$,
since the derivative of the cutoff contributes $M$. It tends to
the free axial current by Algebra Theorem 2 with the field comparison
of [Older fields](../overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md)
and the normalization in
[Axial profile §§2–3](../overlap_adjoint_20261205/overlap_axial_profile_cross_family_review_dec27.md).
Use the same reference and phase convention as in Symmetry (17).
In the free limit its flux acts by $+1,-1$ on the two gluino
chiralities and zero on curvatures. This extends to Wick monomials
by the free linear change of variables. The rotation commutes with
derivatives in the inner ball and neutral Wick subtractions, and the
flux on the vacuum is zero. Thus the limiting shell matrix is the
limiting ordinary matrix times $F^0$, proving (4).

**Using only known variations on the exterior.** The above free
pairings need not be generated by quadratic free fields. At each
large fixed $l$, replace the exterior probes by linear combinations
of words of the 30 lowest physical fields. Choose the profiles in
the free separation argument with the exterior on the opposite side
of a plane beyond the annulus. This is another nonempty open set.
By [Generation Theorem 2(b)](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md)
the reflected probe vectors are approximable in that half-space.
By the positive form this approximates all finitely many ordinary
and axial pairings to within $1/l$, after taking account of the
actual norms of the interior vectors. Preserve parity. Invert the
new ordinary matrix. Equation (4) is unchanged. Use the **actual**
variations of the new probes for (2), known from the low multiplet,
including derivatives and stress terms on individual fields.
Convergence of the variations of the old probes to those of the
new ones is unnecessary. Equation (3) is exact for the new probes.
One can also retain the old probes and measure their variations by
a second exterior shell.

These are constructions of limiting coordinates. On any particular
cut all the matrix elements can be read with the original denominator
and the signed projection of [Signed extraction](signed-charge.md).
The choice of the probe list, including a nonsingular minor, is made
on the limiting functional. Uniform error estimates for this choice
on a finite gauge ensemble are a separate problem.

## 3. The data needed from the pairs

Use homogeneous free coordinates
$V=Y\oplus Z\oplus A$, $Z=d^0 Y$, $A$ the relative invariant jets
of First §1. Take the free monomials for $A$, so that $F^0$ acts on
$A_{N,r}$ by $r$. At finite $l$ let
\[
 C=d_{ZY},\qquad
 i=\iota_A-\iota_Y C^{-1}d_{ZA},\qquad
 \pi=p_A-d_{AY}C^{-1}p_Z .                                           \tag{5}
\]
Here $\iota$ and $p$ denote coordinate inclusions and projections.
The limit of $C$ is an isomorphism, its inverse is uniformly bounded
and filtered, and both $i,\pi$ tend to the free maps. These maps
depend only on columns out of $Y$ and rows into $Z$. They need
no reading from $A$ to $A$. For example, those pair data can be
obtained directly by exterior Ward readings of $\gamma qj$, using
only the prescribed rows and columns. They include the lower
entries on those rows and columns. Dropping these entries could
alter an instanton coefficient.

For $T=\pi d i$ the relations are
\[
     di=iT,\qquad \pi d=T\pi,\qquad \pi i=1,\qquad
           T=d_{AA}-d_{AY}C^{-1}d_{ZA}.                               \tag{6}
\]
Indeed the columns $Y,dY$ span a contractible subcomplex because
$d^2=0$ and $C$ is invertible. The section in (5) has zero $Z$
coordinate and so does its image by $d$. These two conditions
characterize its range. This proves (6) by passage to the quotient.
All these arguments apply on the actual finite physical complex.

Now put
\[
     F_A=\pi F i,\qquad G_A=\pi(K-E)i .
\]
Multiplying (3) by $\pi,i$ gives
\[
                    T+TF_A-F_AT=G_A.                                 \tag{7}
\]
The intermediate $F$ may send a surviving jet into an eliminated
pair. The chain properties in (6) are what make (7) exact.

## 4. The inversion

Write $T=T_0+X$ with $T_0$ its actual associated graded matrix.
Use this matrix in the chosen normalization, including any transport
from the supplied perturbative coordinates. It can also be read on
the diagonal alone. A diagonal rank table does not specify it.

Let $\mathcal L$ be the space of matrices on the jets with blocks
\[
                    (N,r)\longrightarrow(N-4s,r+1-4s),
                        \qquad s\ge1 .
\]
Use a basis orthonormal within each jet block, the Frobenius norm,
and the orthogonal coordinate projection $P_<$ onto this space.
The exact weight and charge rules of First §2 give $X\in\mathcal L$.
Define
\[
 \begin{split}
  \mathcal D_F Z &=P_<\big(Z+ZF_A-F_AZ\big),\\
  b&=P_<\big(G_A-T_0-T_0 F_A+F_A T_0\big).
 \end{split}
\]
Then for every sufficiently large $l$ on the fixed cut,
\[
                \boxed{\quad X=\mathcal D_F^{-1} b .\quad}           \tag{8}
\]
In fact write $R_A=\bigoplus_{N,r} r\,1_{N,r}$ and
$\eta=\|F_A-R_A\|_{\rm op}$. By (4)–(5), $\eta\to0$.
With $F_A=R_A$, the multiplier on the indicated block is
\[
                     1+r-(r+1-4s)=4s .
\]
On $\mathcal L$ the difference from this positive diagonal has
operator norm at most $2\eta$. Thus for $\eta<2$
\[
       \|\mathcal D_F^{-1}\|\le(4-2\eta)^{-1},\qquad
       \|\widehat X-X\|_{\rm Frob}\le
          \frac{\|\mathcal D_F\widehat X-b\|_{\rm Frob}}{4-2\eta}.     \tag{9}
\]
The proof uses the lower bound on the singular values. It does not
require normality of $F_A$. Solving separately for each $s$ while
ignoring the other $s$ in $\mathcal D_F$ would in general give a
different answer. On the diagonal the limiting multiplier is zero.
This method deliberately uses the given charge-preserving part.

If measured $\widehat F_A,\widehat b$ have errors at most
$\delta_F$ in operator norm and $\delta_b$ in Frobenius norm, a
valid denominator for (9) is
$4-2\|\widehat F_A-R_A\|_{\rm op}-2\delta_F$ when positive. In its
numerator use the residual in the measured equation plus
$\delta_b+2\delta_F\|\widehat X\|_{\rm Frob}$. Matrix errors here
must include calibration, test inversion, pair transport and both
limit errors. The identity uses actual finite-radius readings,
so that there is no division of a short-distance approximation
error by the scaling factor of a lowering entry.

## 5. Lifting and normalization

On each diagonal choose a splitting into pairs and cohomology
representatives as in [Reduction (2)](reduction.md). Call its
section $i_0$, projection $\pi_0$, and contracting homotopy $h_0$
with $T_0h_0+h_0T_0=1-i_0\pi_0$. It is distinct from the free
pair removal in §3. With $X_s$ the individual blocks in (8), the
first two remaining components on these representatives are
\[
       \pi_0 X_1 i_0,\qquad
       \pi_0(X_2-X_1h_0X_1)i_0 .
\]
The whole matrix is $\pi_0 X(1+h_0X)^{-1}i_0$. This finite sum
follows by eliminating the pairs as in (6), or expanding the inverse
of their strictly perturbed pivot. Its first component is precisely
the first page differential. A later component is subject also to
the previous cancellations. In the reflected convention the three
candidate first arrows through $N=16$ all use the multiplier **four**.
In the physical basis restore $\gamma^{-1}$ and the field changes
on both sides. The reconstruction is equivalent to the full charge
by the explicit transformations (5)–(6) and the diagonal splitting.
At a fixed $l$ compatible splittings can be restricted to smaller
cuts. With different $l$ one transports by the physical fields,
including the pair bases. Uniqueness in (8) identifies the actual
matrix in each of these charts.

The bounded inverse in (9) controls the axial equation only. In
particular it gives no uniform bound for the homotopy $h_0$ on
small nonzero diagonal pivots. Nor is $K-E$ inferred from the free
integer action. Measuring the residual with varied probes uses
physical correlators, just as direct Ward reconstruction does. This
formula separates the response to the anomaly and the failure of
the chosen local projection to intertwine the charge. It is not an
evaluation from the perturbative data or $\xi$ alone.

## 6. Finite replay

[The rational solver](axial_inversion.py) builds (5) and (8) and
checks the unused equations. Run
`python3 -I -B -W error test_np_axial.py`.
[The examples](test_np_axial.py) use a nilpotent matrix on seven
coordinates, including a free pair and one direction outside the
measured cut. At five sizes of mixing, dropping the residual changes
the solution, as does ignoring the off-diagonal entries of the
linear system. At distance two from the limiting charge a singular
example is possible. These examples test algebra, with no lattice
data. The [single-column formula](index-response.md) uses a different
subtraction that avoids solving across different source columns.

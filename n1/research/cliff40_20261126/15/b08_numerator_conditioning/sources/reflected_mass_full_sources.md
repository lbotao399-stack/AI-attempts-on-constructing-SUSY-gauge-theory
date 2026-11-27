# Complete physical source norms at reflected bare mass

27 November 2026. Human operator: Li Botao.
Author of the reflected-mass comparison and complete integration:
ChatGPT, GPT-6 Astra Pro, /root/source_norm_research.
Normalization and scope review suggestions: /root. Independent analytic
review is separately attributed to /root/mass_domain_research.
These are separately attributed internal AI roles, not external review.
Task: Issue 149, original Wilson B08. Input PR166:
30810e06fc34b9fec1fdde22d1fe6f96723cf292.
This is an internal research proof; it does not change an acceptance score.

## 1. Exact statement on the original full source polynomial

All original Majorana fields, gauge links, thermal signs and normalizations
are retained. Use the original Wilson matrix, real unitary charge matrix,
and chirality matrix. Their exact relations are
\[
\operatorname{Re}D_W(0)=
\frac12\sum_\mu(T_\mu-I)^\dagger(T_\mu-I)\ge0,\qquad
D_W(m)^\dagger=\gamma_5D_W(m)\gamma_5,\qquad
(CD_W(m))^T=-CD_W(m)
\tag{1}
\]
at real mass. The oriented Pfaffian at positive bare mass is positive.

The source definitions are those of stage35 full_block_source_probe.md,
equations (3)--(6). The complete row matrix F has r output coordinates,
with unitary skew output charge matrix \(C_o\), and obeys
\[
\overline F C=C_oF,\qquad F\gamma_5=\gamma_{5,o}F,\qquad
[C_o,\gamma_{5,o}]=0.
\tag{2}
\]
Its original ordered Berezin source polynomial is \(P_m(U)\); its
coefficient for the ordered subset I is \(P_{m,I}(U)\). In particular
\[
P_{m,\varnothing}(U)=
\frac{\operatorname{Pf}(CD_W(m;U))}{\operatorname{Pf}(C)},\qquad
\|P_m(U)\|_t^2=\sum_I t^{|I|}|P_{m,I}(U)|^2,\quad t\ge0.
\tag{3}
\]
The sum is over every subset, including the empty subset and full
saturation. Odd coefficients vanish by the original fermion parity.

At every compact gauge field, every real bare mass, and every \(t\ge0\),
\[
\boxed{\displaystyle
\|P_m(U)\|_t
\le
\frac{\operatorname{Pf}
 [C(D_W(|m|;U)+tF(U)^\dagger F(U))]}
 {\operatorname{Pf}(C)}.}
\tag{4}
\]
The right side is a nonnegative comparison polynomial, strictly positive
when \(|m|>0\). It does not replace
the original law or its physical normalizer. At negative mass its mass
argument is \(|m|\), not m. The known counterexample to a real probe at
the same negative mass therefore does not contradict (4).

The actual repeated hierarchical rows satisfy (2) pointwise. Every
hierarchical transport is a real orthogonal adjoint transport, acts on
all four spinors as the identity, and includes the original seam sign.
Their dependence on several time slices causes no restriction in (4).
For arbitrary requested rows, the existing four-row completion
\(f,\overline f C,f\gamma_5,\overline f C\gamma_5\) retains all
requested ordered coefficients. This only enlarges the external tag
list; it neither modifies nor removes any physical field.

## 2. The exact norm identity, including the imaginary chirality factor

For invertible original matrices put
\[
H=\gamma_5D_W(m),\qquad
K=FH^{-1}F^\dagger,\qquad
G=FD_W(m)^{-1}F^\dagger=K\gamma_{5,o}.
\tag{5}
\]
Here H and K are Hermitian. These are the same temporary matrices used
in stage35 full_block_source_probe.md, section 7; they do not define
source coefficients at kernels. Conditions (2) give
\[
F^TC_o=CF^\dagger,\quad
(F^\dagger F)^TC=CF^\dagger F,\quad
[F^\dagger F,\gamma_5]=0.
\tag{6}
\]
The source covariance is \(GC_o^{-1}\), a skew matrix with the same
singular values as G. The full exterior norm is consequently
\[
\|P_m(U)\|_t^2
=|P_{m,\varnothing}(U)|^2
       \det(I+t^2G^\dagger G)^{1/2}.
\tag{7}
\]
Each skew singular value occurs twice. Thus (7) is exactly the product
of the squared norms of all two-generator factors, rather than an
estimate keeping selected degrees.

The determinant identity and \(G=K\gamma_{5,o}\) give
\[
\begin{aligned}
\det[D_W(m)+it\gamma_5F^\dagger F]
 &=\det D_W(m)\det(I+itK),\\
|\det(I+itK)|^2&=\det(I+t^2K^2).
\end{aligned}
\tag{8}
\]
Combining (7)--(8) proves the exact identity
\[
\boxed{\displaystyle
\|P_m(U)\|_t
=\left|
\frac{\operatorname{Pf}
 [C(D_W(m;U)+it\gamma_5F^\dagger F)]}
 {\operatorname{Pf}(C)}
\right|.}
\tag{9}
\]
The factor is \(it\gamma_5F^\dagger F\). Replacing it by
\(itF^\dagger F\) would invalidate this identity.
Both sides of (9), after squaring, are continuous polynomials in the
original entries and source rows. The original source coefficients
are complementary Pfaffian minors. Continuity therefore proves (9)
at every kernel, including nonzero saturated coefficients there.

## 3. The complete determinant comparison

This argument is a full invertible choice of spinor basis; both
chirality blocks and every off-diagonal kinetic block remain. Write
the complete zero-mass Dirac matrix and source Gram in this basis as
\[
D_W(0)=
\begin{pmatrix}K_+&A\\-A^\dagger&K_-\end{pmatrix},\qquad
F^\dagger F=
\begin{pmatrix}R_+&0\\0&R_-\end{pmatrix},
\quad K_\pm\ge0,\quad R_\pm\ge0.
\tag{10}
\]
These properties follow from (1) and (6). The subscripts here only
label the two retained blocks in this finite matrix calculation.

The diagonal blocks in the imaginary probe (9) are
\(K_\pm+mI\pm itR_\pm\). Their positive comparison blocks are
\(K_\pm+|m|I+tR_\pm\). For each choice of the sign, the doubled
matrix has the following complete positive decomposition:
\[
\begin{aligned}
&
\begin{pmatrix}
K_\pm+|m|I+tR_\pm&K_\pm+mI\pm itR_\pm\\
K_\pm+mI\mp itR_\pm&K_\pm+|m|I+tR_\pm
\end{pmatrix}\\
&=
\begin{pmatrix}K_\pm&K_\pm\\K_\pm&K_\pm\end{pmatrix}
+
\begin{pmatrix}|m|I&mI\\mI&|m|I\end{pmatrix}
+
t\begin{pmatrix}R_\pm&\pm iR_\pm\\\mp iR_\pm&R_\pm\end{pmatrix}
\ \ge0.
\end{aligned}
\tag{11}
\]
For nonzero m the comparison blocks are positive definite.
Congruence of (11) by their inverse square roots shows that each
normalized diagonal block is a contraction. Normalize the entire
Dirac matrix by those same two inverse square roots. The imaginary
probe becomes
\[
\begin{pmatrix}T_+&B\\-B^\dagger&T_-\end{pmatrix},
\qquad \|T_+\|\le1,\quad\|T_-\|\le1,
\tag{12}
\]
whereas the reflected real probe becomes
\[
\begin{pmatrix}I&B\\-B^\dagger&I\end{pmatrix}.
\tag{13}
\]
All determinant congruence factors are identical and positive.

The diagonal blocks of (12) times its adjoint are
\[
T_+T_+^\dagger+BB^\dagger\le I+BB^\dagger,\qquad
B^\dagger B+T_-T_-^\dagger\le I+B^\dagger B.
\tag{14}
\]
The determinant inequality for a positive block matrix, applied to
this full product, and then determinant monotonicity give
\[
\begin{aligned}
\left|\det
\begin{pmatrix}T_+&B\\-B^\dagger&T_-\end{pmatrix}\right|^2
&\le
\det(T_+T_+^\dagger+BB^\dagger)
\det(B^\dagger B+T_-T_-^\dagger)\\
&\le\det(I+BB^\dagger)\det(I+B^\dagger B)\\
&=\det(I+B^\dagger B)^2\\
&=\left[\det
\begin{pmatrix}I&B\\-B^\dagger&I\end{pmatrix}\right]^2.
\end{aligned}
\tag{15}
\]
For completeness, the first inequality follows by taking a Schur
complement when a diagonal block is positive definite: the
subtracted term is positive, so the second Schur block has determinant
at most that of the original second block. Adding an arbitrarily
small positive identity proves the singular case by continuity.

Undo the common congruence, take the nonnegative square roots in
(15), and then use the full Pfaffian square identity. The reflected
real probe has positive orientation since its real part is positive
and it connects continuously to the original positive-mass matrix.
Equations (9) and (15) prove (4). At m=0, continuity from positive
m proves the result, even if both the original Dirac matrix and
the positive comparison block have kernels.

## 4. Normalization by the same original signed partition

For real \(m>-1\), the original positive thermal trace gives
\[
\frac{Z(|m|,\beta,0)}{Z(m,\beta,0)}
\le
\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
\tag{16}
\]
This is the accepted canonical mass comparison, applied with mass
increase \(|m|-m\). No absolute partition is substituted for Z.

Use the existing local inverse-moment constants from
stage35_followup conditional_density_and_full_sources.md:
\[
M(g)=\frac{e\pi^2\,4^{27}49^6}{32}
       \left(1+\frac{48\sqrt3}{g^2}\right)^3,\qquad
p_L=L^3(3L-4),\qquad g^2=4/\beta.
\tag{17}
\]
The auxiliary cubes have side L, divide every lattice period, and
contain \(4(L-1)L^3\) internal links. Let \(B_F\) be the existing
deterministic source budget \(\sum_{\rm cubes}b_{\rm cube}\),
where \(\|F|_{\rm cube}(U)\|^2\le b_{\rm cube}\).
Assume \(p_L>r/2\); L is fixed once the finite complete physical
source list is fixed.

At the nonnegative reflected mass the old theorem gives, for every
integer \(1\le j\le r/2\),
\[
\mathbb E_{|m|}
 \|FD_W(|m|)^{-1}F^\dagger\|^j
\le M(g)^{4(L-1)L^3}\frac{p_L}{p_L-j}
                (1024L^6 B_F)^j.
\tag{18}
\]
The exact positive real-probe determinant identity bounds its
Pfaffian ratio by
\((1+t\|FD_W(|m|)^{-1}F^\dagger\|)^{r/2}\).
Thus (4), (16), and every term of the finite binomial give
\[
\boxed{\begin{aligned}
\frac1{Z(m,\beta,0)}\int e^{-\beta S_W/4}\|P_m(U)\|_t\,dU
&\le\left(\frac{1+|m|}{1+m}\right)^{6N^4}\\
&\quad\times\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{r/2}\binom{r/2}{j}
 (1024L^6tB_F)^j\frac{p_L}{p_L-j}
\right].
\end{aligned}}
\tag{19}
\]
This is a summed full source norm, valid at every prescribed \(t\ge0\).
The same estimate at zero reflected mass follows from continuity
of the entire source polynomial and its positive real probe;
no inverse is used to define a saturated coefficient.

For each subset I of size \(2k\), taking the auxiliary probe value
\(t=(1024L^6B_F)^{-1}\) in (19) gives
\[
\boxed{\begin{aligned}
\frac1{Z(m,\beta,0)}
\int e^{-\beta S_W/4}|P_{m,I}(U)|\,dU
&\le
\left(\frac{1+|m|}{1+m}\right)^{6N^4}
(1024L^6B_F)^k\\
&\quad\times\left[
1+M(g)^{4(L-1)L^3}
\sum_{j=1}^{r/2}\binom{r/2}{j}\frac{p_L}{p_L-j}
\right].
\end{aligned}}
\tag{20}
\]
This use of a probe value estimates a coefficient; it changes no
prescribed external source radius. If \(B_F=0\), all nonempty
source coefficients vanish identically and (20) has that meaning.

For arbitrary fixed external radii \(\rho_A>0\), the normalized
physical source polynomial has empty coefficient exactly one.
The complete weighted coefficient sum is consequently bounded by
one plus the right side of (20), summed over every nonempty even I
with weight \(\prod_{A\in I}\rho_A\).
The radii are not decreased with the ultraviolet cutoff.
An arbitrary bounded joint spacetime gauge spectator multiplies
these absolute bounds by its actual pointwise supremum.
Disintegration by any retained gauge map preserves the gauge-L1
bound; its empty coefficient has absolute gauge-L1 norm bounded by
(19) at \(t=0\), and that norm can exceed one at negative mass.
The assertion that the empty coefficient is one applies only after
the complete signed gauge integration and physical normalization.
No supremum of conditional ratios at individual retained fields
is asserted.

## 5. Actual fixed physical resolution and the remaining mass obstruction

For the actual repeated hierarchical block row of physical side R,
the old exact Gram calculation is
\[
F_b=R^{-3/2}b^{-1/2}Q_b,\qquad b=R/a,\qquad
B_{F_b}=\frac{a}{R^4}.
\tag{21}
\]
Stacking finitely many complete twelve-output physical blocks gives
\(B_F\le a\sum_j R_j^{-4}\), including all overlaps and all gauge
dependence of their actual paths. Substitute this budget in every
term of (19) and (20).

On the accepted signed tube
\[
-\frac1{12N^4}\le m\le\frac1{2592},\qquad
\left(\frac{1+|m|}{1+m}\right)^{6N^4}\le4,
\tag{22}
\]
these are uniform complete fixed-resolution source bounds. With
\(a=\ell/N\) and \(g_N^2=K_0/\log N\), every positive source degree
in (20) tends to zero. This conclusion is exact: expand the finite
power of \(1+48\sqrt3\log N/K_0\) in \(M(g_N)^{4(L-1)L^3}\)
and apply, term by term,
\[
N^{-k}(\log N)^s
\le N^{-k/2}\left(\frac{2s}{ek}\right)^s
\quad(s\ge1),\qquad N^{-k}\le N^{-k/2}.
\tag{23}
\]
The full finite source sum therefore has the same conclusion at
fixed positive radii. This extends the earlier positive-bare-mass
absolute source theorem to a stated negative-mass domain.

It does not place a physically visible tuned mass in that domain.
The existing compact Ward/root theorem, equation (12), states
that at \(g_N^2=K_0/\log N\), an odd thermal weight
\(p_-\ge a_0N^{-p}\), with fixed \(a_0>0\) and \(p\ge0\), requires
\[
\limsup_{N\to\infty}
\frac{N[m_N+g_N^2/146279772979200]_+}{\log N}
\le16(4+p).
\tag{24}
\]
For every sequence in (22) with fixed \(K_0>0\), the expression
inside this limsup is bounded below, for all sufficiently large N, by
\[
\frac{K_0N}{146279772979200(\log N)^2}
-\frac1{12N^3\log N},
\tag{25}
\]
which tends to positive infinity. Hence such a sequence cannot
satisfy that visible-channel hypothesis.

The new theorem (4), (19), and (20) does apply on the whole real
signed cap \(|m|\le1/2592\). At larger negative masses its exact
normalization cost remains
\[
\left(\frac{1+|m|}{1+m}\right)^{6N^4}.
\tag{26}
\]
No cutoff-independent bound for (26) on a visible critical
trajectory is proved. Nor are the full conditional background
activity norm, its scale induction, the actual Ward mass root,
or continuum identification supplied.

## 6. Novelty and verification boundary

The full signed trace estimate for slice-local gauge-invariant
spacetime smearings already exists in stage45_curved
pairing_independent_source_bound.md. Its physical time sum is
controlled by the time-l1, spatial-l2 source norm; time summation
itself is not an obstruction.

For the actual hierarchical forest, the existing
hierarchical_majorant_obstruction.md proves that any compatible
slice-local positive Gram majorant has trace budget at least
\(16/(81a^2R)\). The direct time-first forest has budget \(12/R^3\)
but is a different row. Neither the former obstruction nor an
arbitrary joint spacetime spectator is removed by the signed
time-local trace inequality alone.

The new step is the pointwise complete reflected-mass comparison
(4). Combining it with the previously proved local inverse moments
then preserves the actual hierarchical row budget, all source
degrees and their gauge-L1 norm at negative mass. The resulting
narrow-tube conclusion is supporting evidence and is not a
completion of the visible critical-domain gate.

The accompanying 57 declared exact finite checks verify the imaginary-probe
identity, the mass-reflection inequality, singular saturated
coefficients, noncommuting compatible source Grams, and normalization
constants in declared finite examples. The all-size proof is
(1)--(26), not the finite replay. Independent internal AI review
is separately recorded; immutable input dependencies are recorded in
dependency_manifest.json, including whether each verification used
a fresh content fetch or the complete immutable input tree.

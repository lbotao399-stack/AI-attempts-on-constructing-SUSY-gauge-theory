# A physical test for the two weight-four products without a perturbative change of basis

Use the fixed adjoint overlap selection, notation, normalizations and hypotheses of [filtered.md](filtered.md) §§1–2 and R/physical.md §§1–5. Include the two-sided coordinate estimates (5) of O/overlap_chiral_ring_relation_dec27.md on the relevant finite cuts, and use the sector convention of First §1. Only the binary product is used below. The application to lifting uses the final square action and $\xi\ne0$ as in [tower.md](tower.md).

Let $M=a_\ell^{-1}$ at the interior level $\ell$. Use one set of complements through $N=16$ throughout. The physical associated graded charge after free cancellation is denoted by $T_\ell$, restricted to a single $N$. Write $b$ for the number of even letters in free jet coordinates. All spaces in the following calculation are opposite-spin scalars. The letter $p$ denotes the physical coefficient of $X^2$ in the line $Z$ and $u$ that of $SC_4$.

**Result.** There is a test using only the actual charge matrices, normalized field maps and separated sphere at radius $M^{-1}$. For each of the two channels its value $a_\ell$ satisfies, for $\epsilon=1/100$ and sufficiently late levels,
\[
 \begin{array}{ll}
 |a_\ell|\le C M^{-1+7\epsilon} &\text{if the physical coefficient is zero},\\
 |a_\ell|\ge c M^{-6\epsilon} &\text{if it is nonzero}.
 \end{array}                                                    \tag{1}
\]
The constants need not be known for the limiting test. Thus $M^{1/2}|a_\ell|$ tends either to zero or to infinity. The alternatives are invariant under the bounded choices below. The result supplies no effective onset at a single finite level. An estimate deciding one of the alternatives for the selected physical law is still needed.

## 1. Two fixed coordinates on the limiting physical boundaries

In the output space $(N,r)=(12,4)$ set $\mathcal B_\ell=\operatorname{im}T_\ell^{3}$ and $\mathcal K_\ell=\ker T_\ell^{4}$, with superscript the source ghost number. Let $\delta$ be the tree differential. Write $H=H(\delta)$ and $D$ for the derivation induced by the physical two-scale list calculation of R/physical.md (1). Then, with preimages taken in $\ker\delta$,
\[
 \mathcal B_\ell\longrightarrow \mathcal B_* =
       \{v:[v]_\delta\in\operatorname{im}D\},\qquad
 \mathcal K_\ell\longrightarrow \mathcal K_* =
       \{v:[v]_\delta\in\ker D\}.                               \tag{2}
\]
Indeed the first space contains in its limit every tree image by division by $s_\ell$, and lifts of a spanning set of the second images by division by $\alpha_\ell$ (Incoming (I3)–(I5)). The two groups of columns are independent in the limit when bases are selected successively. Alternatively in the splitting of R/physical.md (3), the image is carried by $g_\ell\to1$ from $\operatorname{im}\delta\oplus\operatorname{im}\tau_\ell$, and likewise for the kernel with the tree image and $\ker\tau_\ell$ in $H$. The ranks are constant there by the non-neighbour result. This proves (2) with no comparison of the speed of $g_\ell\to1$ with the loop ratio.

Restrict all colours to a common Cartan line and write $c_{ij},b_{ij}$ for the surviving ordinary jets, with $b=b_{00}$ in the next display only. Use sorted odd letters in increasing lexicographic order of the two indices. On the scalar space put
\[
 f(v)=\tfrac38[b^2c_{01}c_{03}c_{10}c_{30}]v
       -\tfrac1{16}[b b_{01}c_{02}c_{10}c_{11}c_{20}]v .
\]
Here square brackets extract coefficients. A fixed nonzero rescaling of the two types of letters multiplies both terms by the same nonzero scalar. This is the two-coordinate part of [the detector](detector.md), now checked directly on the physical list differential.

**Lemma.** $f(\mathcal B_*)=0$ and $f(\mathcal K_*)\ne0$.

*Proof.* Restriction kills tree images by the common colour direction. The output words tested by $f$ have two even letters and four odd letters. Only lists with three even letters and three ghosts can contribute to $f(EDF)$, since $D$ trades one even letter for a ghost. Every generator of lists is quadratic. At the three positions below, all lists have exactly three factors. On the Cartan line use
\[
 B=b^2,\quad J_i=bc_i,\quad S=c_1c_2,\qquad
 DB=2(\partial_2J_1-\partial_1J_2),\quad DJ_i=\partial_i S,\quad DS=0.
\]
Different normalizations of the invariant scalar product give a common factor per quadratic generator. Ordinary derivatives use the binomial rule. In the scalar projection one must also transform the $J_i$ index. The code projects **after** evaluation, by acting on every surviving jet index. On weight zero it uses $\sum_{j\ge0}(-1)^j F^j E^j/(j!(j+1)!)$ with $E$ changing index 2 to 1 and $F$ the reverse. This fixes invariants and kills nontrivial weight-zero multiplets by the $\mathfrak{sl}_2$ raising and lowering formula. The derivation commutes with rotations.

The full colour ranks are read from R/highest.cpp at $(6,6)$. The dimension $m$ and ranks into and out of each scalar block give the following upper bounds because the modular ranks are lower bounds, with the characteristic-zero scalar dimensions as in R/physical.md §3.

| $(r,b)$ | $m$ | into | out | upper bound on tree cohomology | lower bound by Cartan lists |
|---|---:|---:|---:|---:|---:|
| $(3,3)$ | 47 | 23 | 19 | 5 | 5 |
| $(4,2)$ | 114 | 70 | 38 | 6 | 6 |
| $(5,1)$ | 115 | 75 | 39 | 1 | 1 |

The first two lower bounds use ranks of projected lists over $\mathbb Q$. The third uses a nonzero projected $ED$ image of the middle list space. Thus restriction detects the full tree cohomology at these positions, without a hypothesis about general Cartan localization. [physical_rows.py](physical_rows.py) finds 62 and 88 weight-zero lists before projection at the first two positions. Their projected $D$ images have ranks 4 and 1. Every first image is killed by $f$. The second elimination produces a linear combination in the kernel with $f=3/32$. Specifically it reduces the image columns and carries the identical operations on the original columns. A zero image after Cartan restriction is a zero tree class by the third row. This proves the lemma. $\square$

## 2. Measuring the actual product

Use fixed Euclidean coordinate norms on the reduced spaces, and let $\Pi_\ell$ be the orthogonal projector onto $\mathcal B_\ell$. Define
\[
          f_\ell=f(1-\Pi_\ell).
\]
It annihilates every actual boundary, with no hypothesis on preservation of letter counts at finite level. Its norm is bounded and it tends to $f$. Moreover on $\mathcal K_\ell$,
\[
               |f_\ell(v)|\ \ge c\,\mathrm{dist}(v,\mathcal B_\ell).       \tag{3}
\]
Indeed the unit vectors of $\mathcal K_\ell\ominus\mathcal B_\ell$ have accumulation points on the corresponding limiting unit sphere. The limiting complement is one-dimensional by R/physical.md, Corollary 8 and (2). The lemma proves (3) by compactness. This is where nonvanishing on the limiting **kernel** is essential.

In each input take a unit vector perpendicular to boundaries in the reduced kernel. Write $i_\ell,\pi_\ell$ for the bounded inclusion and projection of First §2. On a fixed $(w,n)$ graded piece put $J_{\ell,w}=M^{w-4}I_\ell$, where $I_\ell$ is the physical field map there. Ring (5) gives
\[
  \|J_{\ell,w}\|+\|J_{\ell,w}^{-1}\|\le C M^{2\epsilon}.
\]
Only the top output is taken here. The lower triangular terms in $I_\ell$ are removed on passing to the grade. The near-identity symmetry adjustment of First is bounded in both directions. The $1/2$ shift of $w$ cancels the $M^{-1/2}$ in the normalized differential, up to a common phase. Thus $J_{\ell,w}i_\ell$ and $\pi_\ell J_{\ell,w}^{-1}$ induce inverse cohomology isomorphisms with norms at most $C M^{2\epsilon}$, by applying each bound to least-norm representatives.

Denote the two input vectors by $a,b$ with dimensions $(7,7)$ or $(3,11)$. Take the top of the sphere expansion $C_{M^{-1}}^0$ of [filtered.md](filtered.md) §2 at order 14, on the two graded arguments. Define
\[
 P_\ell=\pi_\ell J_{\ell,14}^{-1}
   \operatorname{gr} C_{M^{-1}}^0
   (J_{\ell,w_a}i_\ell a,J_{\ell,w_b}i_\ell b),
 \qquad a_\ell=f_\ell(P_\ell).                              \tag{4}
\]
The notation $\operatorname{gr}$ takes the top of a filtered bilinear map. The map at finite radius need not commute with the differential. It can be evaluated by fixing filtered basis lifts and taking the top of the coefficient measured with fixed separating words. The scalar output is in the opposite-spin sense.

By (3) of the binary proof the unnormalized map differs from $\mu$ by a filtered Hom boundary plus a map of norm $O(M^{-1+\epsilon})$. On the graded closed inputs the Hom boundary contributes an actual boundary. The error in (4) is at most $C M^{-1+7\epsilon}$ by the three norm bounds. When the coefficient is zero this proves the upper bound in (1). When it is nonzero, the two fixed physical input cohomology lines and output line have a nonzero bilinear map. The physical input quotient norms are each at least $c M^{-2\epsilon}$, and transport back to the reduced output costs at worst another $M^{-2\epsilon}$ in the lower bound. Apply (3) to the exact product and absorb the smaller sphere error. This proves (1).

## 3. A two-coordinate sufficient estimate after two subtractions

For $X^2$ one can avoid even the moving output projector if a trial residual is controlled. For any reduced incoming vector $k_\ell$ set $R_\ell=P_\ell-T_\ell k_\ell$. If along a subsequence there are positive numbers $\lambda_\ell$ with
\[
 M^{-1+7\epsilon}=o(\lambda_\ell),\quad
 \|R_\ell\|=O(\lambda_\ell),\quad
 \liminf |f(R_\ell)|/\lambda_\ell>0,                          \tag{5}
\]
then $p\ne0$. Indeed $f_\ell(R_\ell)=f(R_\ell)+o(\lambda_\ell)$ and (1) excludes a zero physical coefficient. The full residual bound matters. Testing the two coordinates on a large unsubtracted word is invalid.

Here are explicit trial vectors for the stored rational convention. Write $Q(h)=Q_0+hQ_1+\cdots$ and $P=P_4+hP_3+h^2P_2+\cdots$ where the subscript counts even letters. Solve
\[
 Q_0 k_4=P_4,\qquad Q_0 k_3=P_3-Q_1 k_4.
\]
[residual.py](residual.py) solves these equations over $\mathbb Q$ on the complete bases tested in [detector.py](detector.py). The coefficients in [residual.json](residual.json) use zero-based basis indices in the pinned archive. The three columns below are the values of $f$ before the indicated subtractions.

| Stored product | $f(P_2)$ | $f(Q_1 k_3)$ | $f(Q_2 k_4)$ | after subtraction |
|---|---:|---:|---:|---:|
| $C_2\star C_2$ | $1/9$ | $-41/18$ | $-11/18$ | $3$ |
| $C_0\star C_{4,\rm source}$ | $23/9$ | $17/18$ | $11/18$ | $1$ |

The corresponding trial is $(k_4+h_\ell k_3)/s_\ell$ when the tree scale is $s_\ell$, the loop parameter is expressed in stored units and the input normalizations agree. Rescale the trial with the two input amplitudes if those change. The test (5) permits arbitrary improved primitives. Neither this trial nor a bound on $T_\ell/s_\ell-Q_0$ alone proves (5) at $\lambda_\ell=|h_\ell|^2$. That is the remaining physical estimate. Another sufficient route is the small alternative in (1) for $SC_4$, using [weight-four.md](weight-four.md).

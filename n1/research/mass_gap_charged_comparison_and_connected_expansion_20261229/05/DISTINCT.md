# Sharp square-root factorial bound with distinct slots and weak four-dimensional decay

This strengthens (1) of [README.md](README.md) for a **specified subfamily**. It sums the two exposed trees inside the placement estimate. The signed residual minor and the adaptive primitive restriction are unchanged.

## 1. Hypotheses and conclusion

Use the same labelled occurrences and slot-hit mass (5), now with any fixed $H>\sqrt L$. Choose $L\ge1$ bounding the Euclidean row and column norms. Let

$$
 A_{xy}=\max(|C_{xy}|,|C_{yx}|)/L.
$$

Suppose that each shell $2^{-3(s+1)}<A_{xy}\le2^{-3s}$ has at most $B2^{4s}$ choices of $y$ given $x$, with $B\ge1$. This follows from uniform weak $\ell^{4/3}$ bounds in both directions. Impose a fixed capacity $b\ge1$ on the number of slots with the same coordinate in each admissible list, before opening the marks. Distinct signed coordinates allow $b=2$ when the site index includes spin and colour but omits the sign. A bounded extra multiplicity also works.

Let $K_V^{[b]}$ be the primitive sum restricted to such lists. Then

$$
 \boxed{\|K_V^{[b]}\|_{\rm Schur}\le (C_{B,b,H/\sqrt L}\eta)^V\sqrt{V!}.} \tag{6}
$$

The constant is independent of the volume and vertex degrees. In conjunction with [the flat-band test](BARRIER.md#3-a-separate-test-with-the-original-flat-band), exponent $1/2$ is sharp for the absolute exposed-tree method on this class. The example in §2 of that note only has the row and slot bounds, with no uniform weak $\ell^{4/3}$ bound.

The position of the capacity restriction matters. Regions §2 discards zero incoming words and keeps distinct signed labels. For a final expansion in the same convention this estimate applies whenever the list in the coordinates **used by the contractions** has the stated capacity. Applying a primitive graph filter to unreduced labelled occurrences and reducing the exterior product first can give different intermediate objects. We do not silently replace one by the other. A useful option is to keep the original input site labels and absorb projections into the covariance, when the weak bounds survive as in §4.

## 2. Count the trees at each placement, then square

Fix degrees $d_i$, row counts, the marks, a root slot coordinate, and $D=\sum d_i$. Write $n=V-1$. For a list $z$ of the actual vertex labels let $W(z)$ be the product over occurrences of $|c_\alpha|H^{d_\alpha}$ with its admissibility and root restrictions. In (4), take the Gram bound and sum orders as before. With $m=(D-2)/2$ and after taking out $2^n L^m H^{-D}/V!$, the remaining weighted sum of sparse partial matchings is bounded by

$$
 \sum_z W(z) Z(z)^2,\qquad
 Z(z)=\sum_T\prod_{e\in T} A_e.
$$

Here $T$ ranges over all occurrence trees directed towards the root, with one endpoint slot at each end of each edge. Arbitrary slot reuse in this enlarged single-tree sum is harmless. For every sparse partial matching the selected ordered pair of trees determines its slot pairs by union. The injection contributes no further multiplicity factor. The enlargement to independent trees is made **after** proving that both trees exist.

For each nonroot occurrence $i$, specify a shell $s_i$ for its edge to its parent, and write $N_s(z)$ for the count of such trees. Zero entries contribute nothing. Put $B'=bB$. Two different estimates hold simultaneously.

1. At a fixed admissible placement there are at most $d_i$ choices of the child endpoint, then at most $\min(D,B'2^{4s_i})$ parent slots anywhere in the list. Ignoring cycles and root reachability gives
$$
 N_s(z)\le\prod_{i\ne r}d_i\min(D,B'2^{4s_i}).
$$
2. After summing placements,
$$
 \sum_z W(z)N_s(z)\le\eta^V D^n\prod_{i\ne r} B2^{4s_i}.
$$
Indeed each child first chooses a parent **slot position**, at most $D$ choices, determining a parent occurrence. Retain only choices giving trees. For each such choice drop capacity and other list exclusions, retaining the root constraint. Prune the children. Summing all eligible child slots with their vertex label uses the full slot-hit sum at each of at most $B2^{4s_i}$ coordinates. This already pays for the child slot choice. No extra degree factor occurs here.

Multiply the two bounds to estimate $\sum W N_s^2$, and use the triangle inequality in weighted $\ell^2(W)$, or expand the square and use Cauchy-Schwarz for each pair of shells. Only finitely many positive magnitudes occur at finite volume. With $Z\le\sum_s N_s\prod_i2^{-3s_i}$ this gives

$$
 \|Z\|_{2,W}\le \eta^{V/2}D^{n/2}
 \prod_{i\ne r}\left(\sqrt{d_i B}\,
 \sum_{j\ge0}2^{-j}\sqrt{\min(D,B'2^{4j})}\right).
$$

Take the least nonnegative integer $h$ with $D\le2^{4h}$. Each scalar sum is at most

$$
 \sqrt{B'}\sum_{j\ge0}\min(2^j,2^{2h-j})
 \le 3\sqrt{B'}\,2^h\le6\sqrt{B'}\,D^{1/4}.
$$

The first $h$ terms form an increasing geometric sum, and the tail decreases geometrically. There is no logarithmic loss at the critical exponent. Squaring yields

$$
 \sum_z W(z)Z(z)^2\le \eta^V (36BB')^n D^{3n/2}\prod_{i\ne r}d_i. \tag{7}
$$

Sprint05ScalePairs verifies the count-square step, weighted cross-shell inequality and truncated dyadic sum. Sprint05ScaleSum combines these for the full product of shell choices at any cutoff. Its $P$ can be taken to be $(B')^n\prod_{i\ne r}d_i$ and $Q=\eta^V D^n B^n$, since $\min(D,B'2^{4j})\le B'\min(2^{4h},2^{4j})$. Restrict the placement type to admissible lists or set $N_s$ to zero off them.

### An independent count for the exponent

The following count provides a second proof of the order in (7), with a different constant. For the symmetric normalized magnitudes $A$ write
$N_x(q)=\#\{y:A_{xy}>q\}\le K q^{-4/3}$ for $0<q\le1$, by summing the shells. Set $\tau=D^{-3/4}$, $g(a)=\max(a,\tau)$ and $h(a)=a^2/g(a)$. At each placement apply Cauchy–Schwarz over the enlarged rooted trees with their endpoint slots,
$$
 Z(z)^2\le\left(\sum_T\prod_{e\in T}g(A_e)\right)
             \left(\sum_T\prod_{e\in T}h(A_e)\right).
$$
For any child slot $x$ the sum of $g$ over possible parent slots is at most
$$
 D\tau+b\int_\tau^1 N_x(q)\,dq
 \le (1+3bK)D^{1/4}.
$$
Dropping the tree constraint in the first factor therefore costs at most
$[(1+3bK)D^{1/4}]^n\prod_{i\ne r} d_i$. For the other factor,
$$
 \sum_y h(A_{xy})\le
 \tau N_x(\tau)+\int_\tau^1 N_x(q)\,dq
 +\tau^{-1}\int_0^\tau 2qN_x(q)\,dq
 \le 7K D^{1/4}.
$$
Choose the parent slot position for each child in at most $D^n$ ways and retain actual trees. Dropping list exclusions now permits leaf summation. At each step the slot-hit norm pays for the child label and the choice of its endpoint together. With the root constraint, the weighted second factor sums to at most $\eta^V D^n(7K D^{1/4})^n$. The product gives
$$
 \sum_z W(z)Z(z)^2\le \eta^V[7K(1+3bK)]^nD^{3n/2}\prod_{i\ne r}d_i .
$$
The capacity hypothesis was used only in the first factor. The degree summation in §3 now applies unchanged. This alternative checks the exponent independently of the dyadic product estimate.

## 3. Degree sum, a first moment and one marked covariance

Put $\rho=\sqrt L/H<1$. Restore the at most $D^2$ mark choices and $\prod_i(d_i+1)$ row counts. Since $L^m H^{-D}\le\rho^D$, it remains to bound

$$
 \frac{1}{V!}\sum_{d_1,\ldots,d_V\ge4}
 \rho^D D^{3n/2+2}\prod_i d_i(d_i+1).
$$

For $p=3n/2+2$, $\rho^{D/2}D^p\le(2p/(e|\log\rho|))^p$ by maximizing on the positive real axis. Since $p=3V/2+1/2$, this is at most $C_\rho^V (V!)^{3/2}$ by $V!\ge(V/4)^V$. The other half of $\rho^D$ gives the finite product of single-degree sums. This proves (6), including the common exponential divisor. The proof tolerates any extra fixed polynomial of $D$.

**Neutral first moment.** If $A_{xy}\le C(1+d(x,y))^{-3}$ and (5) also pays a factor $1+\operatorname{diam}\alpha$, (6) holds for the Schur sum weighted by $1+d$ between external sites. For either tree its path bounds this weight by $R_T=1+\sum_i\operatorname{diam}\alpha_i+\sum_{e\in T}d_e$. For a pair bound the weight by $\sqrt{R_{T_1}R_{T_2}}$. After absorbing the vertex factors, replace each single-tree product by the sum with either no marked edge or one factor $\sqrt{d_e}$ on an edge. Shell $j$ costs there at most $C'2^{j/2}$. The corresponding scalar sum is $O(2^{3h/2})$ by the same split, replacing $2^h$ on this single edge. Thus the squared bound loses at most a fixed polynomial of $D$, included above.

**One variation.** For a coefficient insertion with finite total weighted mass $\eta_*$, root there and sum both external sites. This replaces $\eta^V$ by $\eta_*\eta^{V-1}$. For a covariance variation $D_C$, first extract its one differentiated pair by the cofactor rule. Exclude that pair from the adaptive choices. The extension proof still works. If every crossing edge other than the differentiated one was already chosen, summing block incidences with the two external marks and the two ends of the differentiated pair gives $2|F|+4\ge4V$, impossible for $|F|<2V-2$. At the end discard critical cuts crossed by this extra pair. The remaining cut count and masks are unchanged. Root (7) at either end of the differentiated pair and sum both original marks. The at most $D^2$ new slot choices are affordable. The nonnegative majorant on the two differentiated coordinates therefore has both Schur bounds of order $(C\eta)^V\sqrt{V!}$. Pairing with $|D_C(x,y)|$ costs its trace norm times that Schur bound, by assigning the conjugate phase to the transposed majorant and using trace duality. This gives an entry-sum bound on the differentiated coefficient. These variation statements require unchanged list eligibility, or a separately controlled change of coefficients. They do not differentiate a discontinuous selection.

## 4. Which covariances have the needed shell count

On the flat AP mesh assume a periodic symbol smooth off zero with bounds $|\partial^j Q(p)|\le C_j |p|^{-1-j}$ through order four. The bare fixed-width symbol in Bands has these bounds on the punctured cube by Bands (2) and the conical estimates. For a dressed symbol this remains a hypothesis unless its regularity and relative inverse margin have been established. On each smooth dyadic annulus of radius $s$ above the mesh spacing, the normalized Fourier sum costs $O(s^3)$. Four finite differences in the largest displacement coordinate also give $O(s^3(s|r|)^{-4})$ when the step is small relative to the annulus, using the fourth derivative and the centered displacement. Periodic shifts on a translated AP mesh preserve the summation and $|1-e^{2\pi i r_j/N}|\gtrsim |r_j|/N$. The bottom fixed number of annuli cost $O(N^{-3})$ directly. Summation gives $O((1+d)^{-3})$, hence the desired shell count by four-dimensional ball growth.

Here is a transfer to a localized charged pair, requiring **no** pointwise decay of its difference. Use
$$
 \nu(f)=\sup_{S\ne\emptyset}|S|^{-1/4}\sum_{x\in S}|f(x)|.
$$
A weak $\ell^{4/3}$ count gives this norm by summing the decreasing rearrangement $Cj^{-3/4}$. Conversely take the superlevel set. Uniform bounds on columns give an $\ell^1\to\nu$ bound by the triangle inequality, and rows give the adjoint analogue.

Let $Q_i$ be oblique projections onto the same ranges as orthogonal $\Pi_i$, using readings $P$ and $P+P_E$ respectively, where $P$ is the fixed plus projection and $P_E$ an orthogonal detector in its complement. Thus $Q_i=Q_i P_{F_i}$ and $P_{F_i}Q_i=P_{F_i}$, with $P_{F_0}=P$ and $P_{F_1}=P+P_E$. Assume uniform $\nu$ on the point rows and columns of $Q_0$, uniform Euclidean point rows and columns of $Q_1$, bounded $\ell^2\to\ell^1$ norms for $\Delta\Pi=\Pi_1-\Pi_0$ and $P_E$, and uniform column $\ell^1$ bounds on $\Pi_1$. These are precise extra inputs. An exponential weight on both sides of the projector difference at a fixed patch implies the projector-difference bound by Cauchy-Schwarz, and a fixed local orthonormal detector basis suffices for its bound.

Since $Q_0Q_1=Q_0$ and $Q_0\Pi_0=\Pi_0$,
$$
 Q_1-Q_0=(I-Q_0)\Delta\Pi Q_1.
$$
Applied to a point column the middle and right factors give bounded $\ell^1$ mass. Hence $Q_1$ has bounded $\nu$ columns. For a row let $w=Q_1^*e_x$. Then $w=Pw+P_Ew$ and $\Pi_1 w=\Pi_1 e_x$. Consequently
$$
 Pw=Q_0^*\Pi_0 Pw
   =Q_0^*[\Pi_1 e_x-\Pi_1P_Ew-\Delta\Pi Pw].
$$
The first equality uses $Q_0^*\Pi_0=Q_0^*$ and $Q_0^*P=P$. Here $Q_i$ fixes its range, so $Q_i\Pi_i=\Pi_i$. The bracket has bounded $\ell^1$ mass. This gives bounded $\nu$ rows as well. The same estimates hold on the convex interpolation. Fixed projections with uniformly summable absolute rows and columns can be absorbed on either side. Indeed a matrix with both sums bounded by $M$ satisfies $\nu(Af)\le M\nu(f)$, by summing over a target set $S$ and maximizing the resulting weights in $[0,M]$ with total at most $M|S|$ on the largest $|S|$ coordinates.

Sprint05ChargedTransfer verifies the two operator identities in a ring with adjoint. This transfer applies to the specific dressed planes only under the stated same-history assumptions. It supplies neither rough exterior probability estimates nor a signed analytic radius.

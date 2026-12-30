# A power for every pair of odd regions in the complete Wilson cofactor

## Scope and immutable inputs

Wilson–Majorana, C14/C18; companion to Issues [145](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/145) and [153](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/153), extending PR #291. Human operator: Li Botao. Derivation: ChatGPT GPT-6 Astra Pro, `/root/ward_mass`. Scientific main input: `3e6e980e15db69fdbd3c2ebe2d620229217efa3a`; existing PR #291 input: `9053048b23a1e2e245baac8bb5bb69750d9521ba`.

The four supplier notes below are read at the **same immutable** PR #268 commit `34fc34ff52a87cc1167109fe04b976ed222040a9`; their unmerged status is retained. This is a pointwise extension of their stated fixed-negative-mass construction, with its hypotheses explicit, rather than acceptance of their whole research program.

1. [Original four-dimensional Pfaffian on the large-curvature sites](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/sparse_wilson_majorana_endpoint.md), the uniform inverse bound and equation (2): complete regular elimination, charge orientation, all source degrees and both antiperiodic arcs.
2. [Regular-reference Ward moments](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/regular_reference_ward_moments.md), the reduced-unitary identity preceding equation (3): the active skew matrix has operator norm at most one.
3. [Saturated active cut](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/saturated_active_cut.md), equations (1)–(3): the one-cut cofactor bound.
4. [Higher odd saturated active cut](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/34fc34ff52a87cc1167109fe04b976ed222040a9/n1/research/openai_november_reproduction_20261201/majorana_elimination/higher_odd_saturated_active_cut.md): the previous first-power bound for two odd regions.

The November donor is the exact arbitrary-source **Dirac** shear in [QCD `Grass/Schur.lean`, `push`, lines 57–78](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78). Its explicit hypothesis is invertibility of the eliminated block `H`; its proof uses shear invariance of the Berezin integral and keeps an arbitrary insertion `x`. It imposes no invertibility hypothesis on the retained Schur block. The native Majorana skew shear, charge orientation and thermal conventions used here are proved in item 1, not imported by identifying the QCD regulator with this one. The five inspected source blobs are recorded in `multiregion_source_manifest.json`.

The new result is an explicit **h-th power**, where exactly `2h` source regions contain odd numbers of elementary gluino rows. The estimate applies to the complete bordered coefficient, including the actual leakage of regularized source rows and the regular contact block. It holds through physical Pfaffian zeros. It does not prove that its geometrical event is typical under the original signed law, a negative Ward endpoint, or a new milestone.

## 1. The full bordered coefficient and its partition

Use the source's fixed-negative-mass domain

\[
m=-d,\qquad 0<d_0\le d\le\frac1{2592},\qquad
3\mid N,\quad N\ge36,\quad \beta=4\log N.
\]

Its matrices and oriented prefactors are `A=CD_m`, `A_*`, `J`, `B`, `p_*`; `S` is its set of active sites. In particular

\[
A=A_*-JBJ^T,\qquad
K=-B^{-1}+J^TA_*^{-1}J,\qquad \|K\|\le1,
\]

\[
\|A_*^{-1}\|\le g^{-1},\qquad
\|\mathbf1_E A_*^{-1}\mathbf1_F\|
\le\frac2g\exp[-\alpha\operatorname{dist}(E,F)],
\qquad \alpha=\log(1+g/32)>0.
\tag{1}
\]

Here `g` is exactly the positive uniform gap proved in item 1. The distance in (1) is the periodic four-dimensional nearest-neighbor distance, so it treats both antiperiodic arcs. `|| ||` is the operator norm; below `|| ||_1` is the nuclear norm, the sum of singular values.

Take `2r` original ordered linear source rows `r_i`, with any bounded gauge-dependent clover coefficients retained. A zero row makes the coefficient zero. Otherwise first divide each row by its Euclidean norm in the proof and restore the product of these norms at the end. Write `R` for the matrix of these unit rows. The exact eliminated source matrix is

\[
u=J^TA_*^{-1}R^T,\qquad
G=RA_*^{-1}R^T,\qquad
M=\begin{pmatrix}K&u\\-u^T&G\end{pmatrix}.
\tag{2}
\]

Equation (2) of item 1 gives, with the inherited ordering,

\[
\frac1{|p_*|}\left|
\frac{\operatorname{Pf}\begin{pmatrix}A&R^T\\-R&0\end{pmatrix}}
 {\operatorname{Pf}C}\right|
=|\operatorname{Pf}M|.
\tag{3}
\]

The omitted equality phase has modulus one, since `Pf(-B^{-1})` has modulus one. No division by the original physical Pfaffian occurs. In particular (2) includes all same-region and cross-region regular contractions, and applies at every zero of that physical Pfaffian.

Assign each source index its original source-region label. Partition **whole active sites** into groups with the same labels and, when needed, additional groups carrying no sources. Every active group has dimension a multiple of twelve. Let `M^0` be the block-diagonal principal part of the full matrix (2) under these labels, and put

\[
\Delta=M-M^0,\qquad M(s)=M^0+s\Delta,\qquad0\le s\le1.
\tag{4}
\]

The physical coefficient is always the endpoint `s=1`. The comparison at `s=0` is used only in the exact polynomial identity below. In particular `Delta` contains all three kinds of cross-block entry:

\[
\Delta=
\begin{pmatrix}
K-K^0&u-u^0\\-(u-u^0)^T&G-G^0
\end{pmatrix}.
\tag{5}
\]

The regularized columns in `u` need not be supported in their original source regions. Their entire leakage `u-u^0` is part of (5). Likewise all cross-region contacts `G-G^0` are restored in (4).

If exactly `2h` groups contain odd numbers of source indices, the theorem is

\[
\boxed{
\frac1{|p_*|}\left|
\frac{\operatorname{Pf}\begin{pmatrix}A&R_{\rm original}^T\\-R_{\rm original}&0\end{pmatrix}}
 {\operatorname{Pf}C}\right|
\le
\left(\prod_{i=1}^{2r}\|r_i\|\right)
\exp(3r/g)\,
\frac{(\|\Delta\|_1/2)^h}{h!}.}
\tag{6}
\]

In (6), `Delta` is formed with the unit rows as above. Its bound has no factor exponential in the number of active sites. All constants in the prefactor depend only on the stated gap and fixed source count. For `h=0`, the same proof gives the bound with the last factor one.

## 2. Complete proof, including the derivative constant

### 2.1 A nuclear-norm bound for every even compression

Let `Q` be any complex skew contraction of even dimension and `E` any skew matrix of that dimension. In a unitary skew singular-value congruence, `E` consists of two-dimensional skew blocks with nonnegative entries `sigma_j`. Thus

\[
\frac12\|E\|_1=\sum_j\sigma_j.
\]

Expand the Pfaffian by choosing any subset of these complete pairs. The complementary principal Pfaffian of the transformed `Q` has magnitude at most one: its squared magnitude is the determinant of a compression whose singular values are all at most one. Therefore

\[
|\operatorname{Pf}(Q+E)|
\le\prod_j(1+\sigma_j)
\le\exp(\|E\|_1/2).
\tag{7}
\]

The same estimate holds after any even-dimensional unitary compression, since operator and nuclear norms do not increase under compression. This argument includes empty compressions and singular matrices.

The active part `K(s)` of (4) is a contraction: `K^0` is the average of sign-conjugates of `K`, and `K(s)=(1-s)K^0+sK`. The same sign averages pinch rectangular `u` and skew `G`, hence

\[
\|u(s)\|_1\le\|u\|_1\le\frac{2r}{g},\qquad
\|G(s)\|_1\le\|G\|_1\le\frac{2r}{g}.
\tag{8}
\]

For the first estimate, the sum of the `2r` column norms of `u` is at most `2r/g`. For the second use the Hilbert–Schmidt product inequality and the unit rows:

\[
\|RA_*^{-1}R^T\|_1
\le\|R\|_2\|A_*^{-1}R^T\|_2
\le g^{-1}\|R\|_2^2=2r/g.
\]

Only in this display, the subscript `2` is the Hilbert–Schmidt matrix norm. Inserting the source augmentation

\[
E(s)=\begin{pmatrix}0&u(s)\\-u(s)^T&G(s)\end{pmatrix}
\]

beside the contraction `K(s) direct-sum 0` costs

\[
\frac12\|E(s)\|_1
\le\|u(s)\|_1+\frac12\|G(s)\|_1\le3r/g.
\tag{9}
\]

Equation (7) consequently bounds **every even-dimensional unitary compression** of `M(s)` by `exp(3r/g)`. This includes compressions that remove source indices; no assumed block support of the eliminated rows is used here.

### 2.2 Derivatives of every order

Apply a unitary skew singular-value congruence to the fixed matrix `Delta`, with nonnegative pair entries `sigma_j`. Expansion of `Pf(M(s)+z Delta)` gives

\[
\left|\frac{d^k}{ds^k}\operatorname{Pf}M(s)\right|
\le k!\,\exp(3r/g)
\sum_{j_1<\cdots<j_k}\sigma_{j_1}\cdots\sigma_{j_k}
\le\exp(3r/g)\left(\frac12\|\Delta\|_1\right)^k.
\tag{10}
\]

The first inequality uses exactly the complementary even-compression bound just proved. The second follows by expanding `(sum_j sigma_j)^k`: its distinct-index terms contribute `k!` times the displayed elementary symmetric sum, and all repeated-index terms are nonnegative. The derivative is zero when its order exceeds the Pfaffian degree. Equation (10) does not use any inverse of `M(s)`.

### 2.3 Odd groups force `h` crossing factors

Each group in `M^0` has an even number of active indices and its declared number of source indices. In a Pfaffian perfect matching, an odd-sized group has an odd, hence nonzero, number of edges leaving that group. Every edge leaving a group is an entry of `s Delta` and meets at most two odd groups. With `2h` odd groups every matching therefore uses at least `h` such entries. Consequently

\[
\left.\frac{d^k}{ds^k}\operatorname{Pf}M(s)\right|_{s=0}=0,
\qquad 0\le k<h.
\tag{11}
\]

For `h>=1`, Taylor's formula with its exact integral remainder and (10) yield

\[
|\operatorname{Pf}M(1)|
\le\frac{\exp(3r/g)}{(h-1)!}
\left(\frac12\|\Delta\|_1\right)^h
\int_0^1(1-s)^{h-1}\,ds
=\exp(3r/g)\frac{(\|\Delta\|_1/2)^h}{h!}.
\]

Equations (3) and multilinearity restore the original row norms and prove (6). Same-region contacts remove two source indices in the same group and preserve its parity. A cross-region contact or source leakage can join odd groups, but its complete coefficient is already one of the crossing entries in (5). This is why the power remains valid for the full restored coefficient.

More explicitly, a matching containing `l` crossing source-to-active entries and `c` crossing regular contacts still needs at least `max(h-l-c,0)` crossing active-to-active entries. The three counts sum to at least `h`. Equation (10) sums every such incidence pattern in the complete matrix (5), including patterns where leakage or contacts supply all the required crossings.

Equivalently, first expand over all regular-contact pairings and then over the group components of each remaining full column `u_i`. A cross-region contact toggles the parity at its two original region labels. A leakage term moves one remaining source from its original label to its chosen active group and toggles those two labels. Starting from `2h` odd labels, these `l+c` moves leave at least `2 max(h-l-c,0)` odd groups. Their remaining active border needs the corresponding number of active crossing pairs. This is an exact multiaffine expansion of the complete source polynomial and explains the restoration term by term, without requiring cancellation between omitted pieces.

## 3. Explicit geometric price for the actual regularized Wilson matrix

Take an integer `rho>=1`. Join two active sites when their periodic distance is strictly smaller than `rho`. Assume no resulting component meets the open `rho`-neighborhoods of two distinct source regions. Assign every component touching a region to that region, and combine **all remaining components into a single source-free group**. This keeps all active sites and every interaction within the large source-free group. Distinct active groups are at distance at least `rho`, and an active group with a different label from a source region is at distance at least `rho` from its gluino support. Suppose the minimum distance between two distinct source supports is `ell>=1`.

Let `S_mark` be the union of the complete active components touching at least one of the open source neighborhoods. Thus this count includes the whole component, not just the sites inside the neighborhood. Every cross-group pair of active sites has at least one endpoint in `S_mark`; there are no cross entries between two source-free components after they have been combined.

For these labels, (1) and (5) give the fully explicit bound

\[
\boxed{
\begin{aligned}
\frac12\|\Delta\|_1\le{}&
\frac{\min(96|S|,192|S_{\rm mark}|)}{g}
\frac{q(1+4q+q^2)}{(1-q)^4}
e^{-\alpha\rho/2}
\\&+\frac{4r}{g}e^{-\alpha\rho}
+\frac{2r(2r-1)}{g}e^{-\alpha\ell},
\qquad q=e^{-\alpha/2}.
\end{aligned}}
\tag{12}
\]

To verify every factor, a distinct-site block of `K` is `J_x^T A_*^{-1}J_y` and has nuclear norm at most `(24/g) exp(-alpha dist(x,y))`: the spin-color block dimension is twelve. The diagonal `-B^{-1}` has no cross-block part. For distance `k>=1`, a four-dimensional periodic shell contains at most

\[
\frac83k^3+\frac{16}3k\le8k^3
\]

sites. Choosing representatives of minimum periodic displacement injects a periodic shell into the corresponding infinite-lattice shell. Thus

\[
\frac12\|K-K^0\|_1
\le\frac{12|S|}{g}\sum_{k\ge\rho}8k^3e^{-\alpha k}
\le\frac{96|S|}{g}e^{-\alpha\rho/2}
\sum_{k\ge1}k^3q^k,
\]

and `sum_{k>=1} k^3 q^k=q(1+4q+q^2)/(1-q)^4`. There is also a bound using only the marked components. Summing over unordered cross-group site pairs bounds half the nuclear norm by `(24/g)` times their exponential weights. Each such pair has an endpoint in `S_mark`, so this sum is at most the sum over `x in S_mark` and all `y` in a different group. Applying the same shell bound now gives `(192|S_mark|/g) exp(-alpha rho/2)` times the same rational function of `q`. Taking the minimum of these two valid bounds proves the first term in (12). The factor two in the marked-site version pays the pairs with just one marked endpoint; it is not omitted.

The collective off-diagonal estimate (1), applied to each unit row, gives

\[
\|u-u^0\|_1\le\sum_{i=1}^{2r}\|(u-u^0)_i\|
\le\frac{4r}{g}e^{-\alpha\rho}.
\]

Finally every cross-region regular contraction has magnitude at most `(2/g) exp(-alpha ell)`. A single skew pair of entries has nuclear norm twice its magnitude. Summing over at most `binom(2r,2)` pairs proves

\[
\frac12\|G-G^0\|_1
\le\binom{2r}{2}\frac2g e^{-\alpha\ell}
=\frac{2r(2r-1)}g e^{-\alpha\ell}.
\]

The triangle inequality for the three blocks in (5) proves (12). Substitution into (6) supplies the `h`-th power of this explicit price. The old single-cut estimate supplied only one power for its two odd groups. Here four odd regions give two powers, six odd regions give three, and all same-region contacts stay included. If the source groups have even cardinalities, `h=0` and this parity argument claims no suppression.

The argument is pointwise in the original gauge fields and applies separately to every ordered source word and every required translated clock. Finite sums of clover leaves and spinor contractions are restored with their literal coefficients. Products defining a Ward determinant still use two independent integrations; no product of already integrated amplitudes is replaced by a same-history four-source coefficient.

If the complete active components attached to **each** source region contain at most `M` sites in total, then `|S_mark|<=2rM`. Equation (12) consequently becomes independent of the volume and of the number of active sites in the source-free group, with its first numerator bounded by `384rM`. This is an assertion about the size of the attached components, not a consequence of the local active-site density. The original spatially summed Ward sources need a bound on the components attached to their entire slices; no local-support assumption is silently imposed on them.

## 4. Exact reduction to the original positive reference law

This paragraph states the statistical input left to prove. Keep the exact same regular reference

\[
Z_* =\int e^{-\beta E(U)}|p_*(U)|\,dU,\qquad
d\nu_*(U)=Z_*^{-1}e^{-\beta E(U)}|p_*(U)|\,dU
\]

as in item 2. It is positive because the regular matrix is invertible. Let the event called `good` be precisely the component-separation condition used above, with any stated component-size bound added. Let `epsilon(U)` be the right side of (12). If each original row has norm at most its stated uniform bound, then the magnitude of the **unchanged signed source integral divided by `Z_*`** is at most

\[
\exp(3r/g)\left(\prod_i\sup_U\|r_i(U)\|\right)
\left[
\mathbb E_{\nu_*}
 \left(\mathbf1_{\rm good}
       \min\left(1,\frac{\epsilon(U)^h}{h!}\right)\right)
+\nu_*({\rm good}^{\rm c})
\right].
\tag{13}
\]

Indeed the pointwise no-parity bound is `exp(3r/g)` by (7)–(9), and on `good` equation (6) gives the additional power. The regular prefactor's complex phase and the original signed coefficient remain inside the original integral; the triangle inequality gives (13). A comparison of `Z_*` with the original signed `Z_N`, when required, is a separate estimate. This reduction asks for components attached to the actual source supports and for their linking event under `nu_*`; a bound on the total active density alone does not settle it.

## 5. What this does and does not pay

This proves a new deterministic, saturated, multiple-region source estimate, including explicit locality constants and complete source/contact restoration. The comparison matrix in (4) is an algebraic device; (6) concerns the original endpoint (3), without changing any field, measure or physical source.

The gap `g` belongs to fixed `d_0>0`. Neither (6) nor (12) supplies a uniform constant as `d_0` tends to zero. Their use in a signed gauge average still requires the actual probability and normalization cost of linking active components under the original law. A global bound on `|S|` alone does not pay that cost. The signed mixed active determinant in PR #292 remains unproved, as do an admissible Ward-tuned trajectory and C14/C18 completion. No score change is requested.

The exact verifier `verify_multiregion_cofactor.py` checks the Pfaffian polynomial, sharp second- and third-order onset, singular active saturation, source leakage, same-region and cross-region contacts, all-order derivative envelopes on rational fixtures, and the integer shell constants. These are finite algebra checks, not a Haar simulation, an external human review or a Lean proof. Its receipt records the commands actually run.

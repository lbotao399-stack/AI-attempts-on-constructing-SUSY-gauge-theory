# Three separated measurements and every ordered sharp row

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09. 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6, author.
[Fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e4be4b0094ee780f6b407aabf49357b27bb8d321).

## 1. A restricted physical source theorem

Adopt [Probe §1](separated_probe.md) of this packet, including the
original hypotheses, schedule, one division, $s,d,N,J,L,u,q,x$,
the two orders of limits and the error classes. All heights belong to
the **original** $D=(1+\Gamma\,\mathrm{sign}(H_W))/2$. Write $E_c$
for the entire projector at $|D|=c$ (at $c^2$ for $D^\dagger D$)
and $\Pi=E_0$. The norm of a centered ket $\mathcal W_s$ is the
Hilbert norm of all coefficients with the indicated ordered slots
first, followed by every ordered subset in the fixed output basis
of $B$. Keep its undivided phase and normalization. A bare word
below uses the original unit contact, with the same normalization.

Let $Y=Y_N\ge1$ satisfy $\log Y=o(u)$. In this note $C_*$ means
an upper bound of the form $P_N Y^C$ with fixed exponent, allowed
to change at each occurrence. Fixed products, bounded powers and
finite sums stay in this class. In particular $C_* L^{-u/8}$
is rapid. Inverse-polynomial distances are allowed, as are
$Y=\exp(\sqrt u)$ and distances of order $Y^{-1}$.

Choose a measurable gauge event with the following properties.

* The kernel dimensions in the two chiralities are $2k_+,2k_-$
  over $\mathbb C$. Take a group of the lowest $l$ **positive**
  quaternionic lines on each chirality with the same heights
  $0<c_1\le\cdots\le c_l\le C a$. Use whole height ties.
  Both $k_\pm$ and $l$ are bounded by fixed integers. Every
  remaining positive height is at least $t$ with $q/t\le C_*$.
  Empty blocks are permitted. Set $W_\pm$ equal to the kernel
  plus the indicated low positive space on that sign and
  $n_\pm=k_\pm+l$.
* There are **three** families of test rows $(U_i,V_i)$,
  $i=1,2,3$. Each consists of $n_+$ plus and $n_-$ minus
  unit quaternionic lines, respectively. A line is a complex
  row and its antiunitary partner. The supporting regions of
  all individual lines, across both signs and all three
  families, are pairwise separated by at least $4h$, where
  $a\le h\le1$ and $1/h\le C_*$. The restrictions
  $U_i|_{W_+}$ and $V_i|_{W_-}$ have least singular value
  at least $\sigma>0$, $1/\sigma\le C_*$. Empty restrictions
  impose no condition. Use $\sigma\le1$.
* When $l>0$ require $c_l/t\le \sigma^2/4$. Section 5 gives
  a version without any specified gap.

Then for any fixed number $b$ of ordered external slots and
actual chiral rows $v_i$ of $B$, with $v_i'$ their counterparts
in $T$, we have
$$
 \boxed{\left[\mathbf1_{\mathcal E}
  \sum_{c(1),\ldots,c(b)\ge0}
  \left\|
    \mathcal W_s((v_iE_{c(i)})_i)
      -\mathcal W_s((v_i'E_{c(i)})_i)
  \right\|\right]\le\epsilon_N.}                                  \tag{1}
$$
The output coefficients of both kets in (1) use the same
unmodified $B$. One may select any fixed subword for replacement
and leave other external rows unchanged. In fact one discrepancy
row $f$ of $F=B-T$ suffices, with all other slots arbitrary
chiral rows of norm at most $\sqrt q\, C_*$ on each draw. This
also allows comparison in all slots of a fixed scalar word,
including the original bare contacts. The coefficients of that
word are summed in absolute value over **independently** named
heights, including zero. Thus bounded arbitrary joint tests,
coarsenings and further restrictions of the event are allowed.

For comparison [Lines (1)](../mass_gap_d01_sharp_lines_20261229/sharp_lines.md)
applies to two like signs on all configurations.
[Mixed (1)–(4)](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md)
pays only weighted or restricted opposite comparisons in general.
Here we use extra information about separated mass insertions
on the actual law. We do not infer that the event has high
probability from an unweighted gauge estimate.

## 2. The saturated minor on the original ranks

At a fixed draw use paired orthonormal column bases $K_\pm$ of
the kernels, and $L_\pm$ of the low positive spaces. The notation
$L_\pm$ is unrelated to the step ratio. Let $X$ be the mixed
plus-to-minus block of $(D^{-1}-1)C^{-1}$ on the positive
complement only, zero on the kernel. Write $Z=qX$. Use the
row and transpose convention of
[Edges (1)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md).
In paired bases $Z_{\rm low}=L_+ D_l L_-^T$ where the two
complex singular values for line $j$ are
$q\sqrt{1-c_j^2}/c_j$. Denote by $Z_H$ the remainder, with
$\|Z_H\|_{\rm op}\le q/t$. It intertwines the height projectors
on the two arguments. Put $k=k_++k_-$ and
$$
       M=p_\perp q^k\prod_{j=1}^l(q/c_j)^2,\qquad
       p_\perp=\sqrt{|\det{}' D|}.                                 \tag{2}
$$
This is a nonnegative gauge function, with no inverse on the kernel.

Suppress the family index. Write $P(\sqrt q\, U,\sqrt q\, V)$
for the complete-line coefficient of all these rows, each
complex row used once in paired order. Then
$$
  G(U,V)=
   \begin{pmatrix} U Z V^T& U K_+\\
                        (V K_-)^T&0\end{pmatrix},
  \qquad
  P(\sqrt q\, U,\sqrt q\, V)=p_\perp q^k|\det_{\mathbb C}G|.        \tag{3}
$$
There are $2(n_++k_-)=2(n_-+k_+)$ rows and columns.
Indeed expand the compulsory top in
[Compression (1)](../mass_gap_u08_spectral_20261228/critical_compression_dec28.md)
on the $2k$ slots used for the kernel. This gives their two
kernel minors and the determinant of the mixed block on the
remaining slots. The permutation signs are the two Laplace
signs up to a common order sign, as is also seen by adjoining
the two sets of compulsory columns and taking the Pfaffian
of the resulting off-diagonal skew matrix. Each kernel slot
supplies $\sqrt q$ and each mixed contraction supplies $Z$.
The fixed source orientation gives the nonnegative modulus
by Square. This proof also applies to dependent rows and to
lists with extra equal numbers of plus and minus lines.

For fixed families $U,V$ the coordinate rows are orthonormal
by disjointness and pairing. Multiply their block rows and
columns in (3) by the inverse of $U[K_+,L_+]$ and the inverse
transpose of $V[K_-,L_-]$. Expanding along the now unit kernel
columns and rows leaves $D_l+E$, where
$\|E\|_{\rm op}\le q/(\sigma^2 t)$. Each positive singular
value of $D_l$ is at least $q/(2c_l)$ eventually. Hence each
singular value of $D_l+E$ is at least half the corresponding
one of $D_l$. Restoring the two determinants gives
$$
       M\le C_* P(\sqrt q\,U,\sqrt q\,V).                           \tag{4}
$$
In particular $G$ is invertible. For $l=0$ this uses just the
two kernel determinants, independently of the size of $Z$.
The empty determinant is one. The argument needs no ratio
between the heights in the group.

By [Probe (1) and §6](separated_probe.md) we get
$[\mathbf1_{\mathcal E}M]\le C_*$. In particular the factor
in (2) is paid even when $p_0=0$ and the actual retained $B\Pi$
is deficient. This is the same saturation scale as in the
[future-ket estimate](../mass_gap_d01_screened_source_range_tail_20261229/d01-actual-future-ket-weighted-aux-noise-on-separated-low-class-dec29.md)
but it comes here from the current marked law.

## 3. Comparing two subtractions on a third region

Take a plus discrepancy row, $z=f/\sqrt q$. For each of the
first two families solve for the single complex row of coefficients
$$
   (\alpha_i,\gamma_i)=(z Z V_i^T,\ z K_+)\,G(U_i,V_i)^{-1},
   \qquad
   R_i=(z-\alpha_i U_i) Z-\gamma_i K_-^T.                         \tag{5}
$$
The coefficients $\alpha_i$ have length $2n_+$, the coefficients
$\gamma_i$ length $2k_-$. Thus $zK_+=\alpha_i U_iK_+$ and
$R_i V_i^T=0$. The term in $K_-^T$ matters even for a row with
no kernel component of its own.

Let $D_i$ be the sites at distance at least $h$ from **every**
support of family $i$. Write $\|R_i|_{D_i}\|$ for the Euclidean
norm of the coefficients of that row on these sites. Then
$$
 [\mathbf1_{\mathcal E} M
    (\|\alpha_i\|^2+\|R_i|_{D_i}\|^2)]\le C_* L^{-u/4}.            \tag{6}
$$
Here is the proof with both determinant ratios.

1. Replace the $j$-th plus line of family $i$ by the actual
   $f$ and its partner, keeping the other physical rows scaled
   by $\sqrt q$. The ratio of this $P$ to (3) is the sum of
   the two squared moduli in the $j$-th pair of $\alpha_i$.
   In fact right multiplication by $G^{-1}$ leaves all other
   rows of the replaced matrix equal to rows of the identity.
   The remaining two-by-two determinant has precisely this
   modulus. In paired bases each block intertwines the
   antiunitaries, including the transposed blocks, since the
   elementary skew unit $J$ is itself quaternionic. So do
   the inverse and the row-replacement product. A row
   $(a,b)$ of the remaining block has partner
   $(-\bar b,\bar a)$ up to the fixed frame sign.
   Sum the ratios over $j$, use (4) and apply the second
   estimate of Probe with $n_++n_--1$ ordinary labels.
   For $n_+=0$ there is no such term.
2. Append $f$ and an extra opposite coordinate $\sqrt q\,e$
   together with their partners. The ratio to (3) is
   $|R_i e^T|^2+|R_i(\mathcal J e)^T|^2$, where
   $\mathcal J$ takes a row to its partner. Indeed border $G$
   by the row in (5), the column
   $\binom{U_i Z e^T}{(e K_-)^T}$ and
   corner $z Z e^T$, each with the paired coordinates.
   The Schur complement has the displayed first row and
   its partner. This gives the ratio by the same two-by-two
   determinant. Sum over representatives at all sites of $D_i$.
   Probe with $n_++n_-+1$ ordinary labels applies because
   the extra site is separated from the **whole** family.
   There is no restriction on the location of $f$.

These are exact complete-line identities, so no conditioning
of $G^{-1}$ is used in (6). They remain true when one family
of columns is empty.

To pass from (6) to the whole microscopic space use the third
family. Its minus rows are supported in $D_1\cap D_2$.
Consequently
$$
 \|(R_1-R_2)V_3^T\|\le\|R_1|_{D_1}\|+\|R_2|_{D_2}\|.
$$
In the high component of the difference the raw $z$ cancels.
That component has norm at most
$(q/t)(\|\alpha_1\|+\|\alpha_2\|)$. The rest is a linear
combination of rows of $[K_-,L_-]^T$. Evaluation on $V_3^T$
controls its norm with loss at most $1/\sigma$, after adding
the high bound once. This holds also when the space is empty.
Since $D_1\cup D_2$ is the entire torus,
$$
 \|R_1\|\le\|R_1|_{D_1}\|+\|R_2|_{D_2}\|+\|R_1-R_2\|.
$$
This proves (6) with the full $\|R_1\|$ on the left. On its
two orthogonal parts this controls $(z-\alpha_1U_1) Z$ and
$\gamma_1$ separately. Inverting only $D_l$ on its positive
block costs at most $2c_l/q\le P_N$. Recover the kernel
component from the first identity following (5) and restore
$\alpha_1 U_1$ on the high block using $q/t$. Writing $P_W$
for the orthogonal projection onto the appropriate $W_\pm$,
we have proved
$$
 [\mathbf1_{\mathcal E} M
       (\|zP_W\|^2+\|z Z_H\|^2)]\le C_* L^{-u/4}.                 \tag{7}
$$
For a minus discrepancy interchange the two families of
chiral rows and use $-Z^T$. The order signs disappear in
the moduli. Every use of $\mathcal J$ above is on a chiral row.

The third measurement is used only to compare the two residuals.
Estimating $z Z_H$ by inverting a compressed low minor and
discarding the high correction would generally leave an error
of order $c_l/t$ with no rapid factor. Here (7) works for a
**fixed** sufficiently small ratio as well.

## 4. Summing independently named heights

Consider any fixed ordered list on a draw, including any fixed
subset of the remaining retained rows. Divide all rows by
$\sqrt q$, so their norms are at most $C_*$. Use the compulsory
form and the exponential of the positive centered skew form.
With normalized rows the common front factor is $p_\perp q^k$
and the positive contractions use $Z$. Expand unmarked rows
into their independent height components too. This dominates
the desired sum by the triangle inequality.

Split the slots between kernel, positive low and high. There
are boundedly many such choices. The kernel takes exactly its
full dimension and contributes its exterior minor. The low slots
have at most $l$ height choices each. Keep the **whole** low
minor for each assignment. A nonzero term has equally many
plus and minus positive low slots. Its mixed determinant in
absolute value is at most the product of their row norms times
$$
       \prod_{j=1}^l \max(1,q/c_j)^2 .
$$
Indeed exterior powers have norms equal to the corresponding
products of leading singular values, and each quaternionic
line occurs only twice in the complex list. This costs at most
$C_*\prod_j(q/c_j)^2$ since $c_j\le C a$. The determinant is
taken **before** any triangle over partners. Applying the
triangle to every low Wick matching first could charge a very
small height too many times.

For the high slots expand into matchings. Each complex row is
used exactly once. A matched pair of opposite chiralities
requires equality of the two heights and satisfies
$$
   \sum_{c\ {\rm high}} |v E_c Z w^T|
          \le \|v Z_H\|\,\|w\|
          \le (q/t)\|v\|\|w\| .
$$
This follows by orthogonality on the two ends, with the same
estimate in reversed order. Thus no count of high eigenvalues
enters. The whole sum is bounded by $C_* M$. If a specified
row is $z=f/\sqrt q$, use its actual projected norm in the
kernel or low determinant, and stop at the first inequality
on its matched high edge. The full sum is then at most
$$
            C_* M\,(\|zP_W\|+\|z Z_H\|).                          \tag{8}
$$
Nothing in this argument requires the retained columns to
span the original kernel.

For the ordinary source convention of
[Compression §1](../mass_gap_u08_spectral_20261228/critical_compression_dec28.md)
expand the extra unit contacts separately. They use the positive
and zero blocks of $q C^{-1}$ in these units. The zero block
wedges to zero against the compulsory top. The absolute sum
over one contact, with its original height equality, costs at
most $q\|v\|\|w\|$ by orthogonality. After fixing the contacted
slots use the preceding estimate on the remaining centered word.
If the distinguished row lies in a contact use $C_*qM$ instead
of (8). This is rapid after integration since $\log Y=o(u)$,
$u=o(N)$ and $q$ decays exponentially in $N$. This argument
concerns the original bare unit contacts, without additional
independently divergent prefactors.

Finally the finite output norm is at most the sum of the moduli
of its fixed number of coefficients. Apply bracket Cauchy–Schwarz
to (8) with (7) and $[\mathbf1_{\mathcal E}M]\le C_*$.
The result is at most $C_* L^{-u/8}$ plus $C_*q$.
A telescoping difference places one $f$ in turn, keeping all
other rows at their original or comparison values with the
bounds of Defect (1). This proves (1).

## 5. A condition on the actual low spaces with no given gaps

Here is a sufficient version involving only bare spectral
projections and spatial restrictions. Fix integers $K,R\ge0$.
For a threshold $b_0\le C a$ with $q/b_0\le C_*$ assume
$k_\pm\le K$ and at most $R$ positive quaternionic lines
below $b_0$ on each side. Let $W_\pm^0$ contain their whole
spaces and the kernel. Put $J_0=6(K+R)$ and take
$H\le1$, $H^{-1}\le C_*$, $0<\nu\le1$, $\nu^{-1}\le C_*$.
Suppose for each sign, for every unit vector of $W_\pm^0$
and every union of at most $J_0$ physical balls of radius
$H$, its norm outside the union is at least $\nu$.             (9)

This condition permits large local peaks. It says that no
linear combination becomes confined, to the specified accuracy,
to finitely many such balls. It follows, for example, if the
compression to $W_\pm^0$ of every radius-$H$ ball projection
has operator norm at most $1/(2\max(1,J_0))$, with
$\nu=1/\sqrt2$. The following construction explains why a
bound on individual numerical eigenvectors alone would be
insufficient.

Tile the torus by $m\le C_d H^{-4}$ cells of diameter at most
$H/10$. For any low subspace obtained by taking the kernel
and an initial segment of whole heights, construct the three
families successively. Within a family and sign choose a unit
vector of the low space quaternionically orthogonal to the
projected rows already chosen for it. At each earlier supporting
cell, of either sign and any family, exclude the ball of radius
$H$ around a point of that cell. By (9) some new cell carries
norm at least $\nu/\sqrt m$ on the remaining sites. Its
normalized restriction there, used as a row via adjoint and
with its partner, has projection of distance at least
$\nu/\sqrt m$ from the previous span. Its supporting cell is
at distance at least $4H/5$ from every previously used cell.
Repeat until the frame is full. Ordinary complex Gram–Schmidt
in paired order gives this diagonal lower bound twice per
line. The projections are contractions. Thus the product of
the complex singular values of each square restriction is at
least
$$
             \sigma=(\nu/\sqrt m)^{2(K+R)} .
$$
Every singular value is at most one, so this is also a valid
least singular value bound. Empty frames cause no problem.
The construction uses $h=H/10$, eventually above $a$.
One can choose the first admissible cell and a unit vector
by ordered projection of a fixed coordinate basis on each
rank stratum. Alternatively (6) follows by pointwise domination
by the same separated sums for **every** choice.

Take $B_*=8/\sigma^2$ and the $R+1$ disjoint half-open bands
$[b_0 B_*^{-j-1},b_0 B_*^{-j})$, $0\le j\le R$.
At least one is empty. Use the first empty band and take $t$
equal to its upper endpoint. All positive heights below $t$
are $<t/B_*$ and the rest are at least $t$. This gives the
required gap and $q/t\le C_*$. The support construction
applies to the resulting whole lower group. This proves (1)
under (9) with no prescribed spacing or comparability.
In particular the theorem allows $H=\exp(-\sqrt u)$,
$\nu=\exp(-\sqrt u)$ and $b_0=q$ simultaneously.

The complementary event, involving arbitrarily many very low
lines or a low direction concentrated in the stated union, is
not paid here. Nor is the absolute smallness of the surviving
$T$ word proved by rapid comparison. These are separate issues
for a uniform physical low tail. The statement is conditional
on the original marked estimates and makes no grade proposal.

Signed by OpenAI Codex GPT-6 under Li Botao.

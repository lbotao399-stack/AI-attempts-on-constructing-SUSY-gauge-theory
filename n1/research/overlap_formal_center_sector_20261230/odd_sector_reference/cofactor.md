# A positive coarse test below the first mass coefficient

Use the [physical data](README.md). This lemma is exact on the
finite lattice. It uses only centered substitution, with the original
positive gauge measure and real auxiliary histories for inequalities.
The lower bound on its **size** will use additional hypotheses in
[normalization](normalization.md).

## 1. An ordered pair at fixed history

Use paired bases $(u,\mathfrak j u)$,
$\mathfrak j u=-J_{\rm spin}\bar u$. In the centered polynomial
of A/occupied_words (1)–(2) with its erratum, form at any level
$$
 \begin{split}
 L_\sigma(f)&=\sigma(fX)(\bar f J_{\rm spin}X),\\
 M_\sigma&=\sum_{x,c}L_\sigma(e_{x,c,\sigma}),\\
 \mathcal T(v)&=\langle\Omega_+,(M_++M_-)v\rangle .
 \end{split}                                                       \tag{1}
$$
The row $e_{x,c,\sigma}$ selects the first spin of a Weyl pair.
Here $X=P_+J_{\rm spin}a^\dagger_{\rm op}+P_-a_{\rm op}$ and
$X_i\Omega_+=0$. The sum in (1) is the same in every paired
orthonormal basis within the two chiralities. Indeed it is
$-X^T C X/2$ by $C=-J_{\rm spin}\Gamma$ and the anticommutators.
At zero external sources A/occupied_words (4) therefore gives
$\mathcal T(\Psi)=c_1$ at the microscopic field. The contact
exponential and the square-root change of external sources do not
enter this particular derivative. The $6V$ signed coefficient
readings are orthonormal in the unitary source coordinates, so
$\|\mathcal T\|=\sqrt{6V}$ on the full ket space.

Let $R$ be any real spin-blind map from the fine lattice to a
coarser one, with the spin signs included, and
$\Phi(\mathcal C_R v;\eta)=\Phi(v;R^T\eta)$. At fixed microscopic
links of odd parity write $2r$ for the nullity of $D$. When $r=1$
let $u$ be a unit vector on the unique quaternionic zero line,
of chirality $\sigma_0$. For a unit paired test $f$ on the output
of chirality $\sigma$, the value
$\langle\Omega_{+,c},L_\sigma(f)\mathcal C_R\Psi\rangle$ is
$$
 \begin{cases}
  c_1\left(|fRu|^2+|fR\mathfrak j u|^2\right)
                 & r=1,\quad \sigma=\sigma_0,\\
  0              & \text{otherwise}.
 \end{cases}                                                       \tag{2}
$$
In the first case the restriction of the two pulled-back rows to
$(u,\mathfrak j u)$ has first row $(a,b)$ and second
$(-\bar b,\bar a)$, since $R$ preserves the paired structures.
Its determinant is the parenthesis. The isolated plus hole has
coefficient $+1$, the minus particle $-1$, by words 141–148.
The sign in (1) cancels precisely this sign. Mixed pairs supply
only their vacuum factors since the zero line consumes both letters.
Equivalently this is W/moments (W2) with one arbitrary pair row and
no opposite insertion. For $r>1$ there are too few letters. This
includes accidental extra zeros on an index of magnitude two. The
zero value does not discard other, higher-degree insertions there.

Summing over the first rows of complete pairs counts each component
of $Ru$ exactly once. It follows that
$$
   \mathcal T_c(\mathcal C_R\Psi)=
       \begin{cases}c_1\|Ru\|^2 & r=1,\\0&r>1.\end{cases}           \tag{3}
$$
The norm is independent of the paired unit vector chosen. No
step uses an inverse of a plus pairing. In particular a single
paired unit test of either chirality is nonnegative and bounded
by the complete sum. This order relation survives integration
over any collection of real histories with positive weights,
including conditioning on held coarse variables. Use the common
full-measure set for the finitely many coefficient identities.
It is enough
to use the inequality on the resulting continuous quadratic
forms, so the test can be selected after holding these variables.

## 2. Actual comparison column and scale

In A/occupied_stationary 50–62 and occupied_integrand 35–58 the
smooth auxiliary map from level $j+1$ to level $j$ is
$e^{\zeta_j/2} S_j$. Here $\zeta_j$ is the fitted **A** wave.
Each row of $S_j$ is $L^{3/2}$ times the expectation of the
transported field at $Ly+r$ given the coarse site $y$.
The law of $r$ is the convolution of four centered uniform boxes
of side $L$ in four dimensions. Include the coordinate-order
average on the paths, using the compatible links and the original
four AP signs. Every transport is an isometry. For each fine site
$x$ the sum over $y$ of the probabilities of $Ly+r=x$ modulo
the fine side is $L^{-4}$. Indeed one box is uniform in the
residues modulo $L$, and fixing the residue leaves exactly one
coarse root for each full displacement. This also handles repeated
images and coinciding endpoints.

Write $w_{y,\alpha}$ for a transported input sample of $\psi$.
The exact dispersion formula, with independent sample labels
$\alpha,\alpha'$ at the **same** fixed links, gives
$$
 L^{-1}\|\psi\|^2-\|S_j\psi\|^2
  =\tfrac12 L^3\sum_y
       {\bf E}_{\alpha,\alpha'}\|w_{y,\alpha}-w_{y,\alpha'}\|^2
  \ \ge 0 .                                                        \tag{4}
$$
No gauge samples have been duplicated. There is equality only
when the transported samples agree at each root. This proves the
uniform upper multiplier for arbitrary rough histories.
It allows complete loss of information on some inputs.
The argument applies to the auxiliary smooth column, irrespective
of whether the measured chain is also present as a separate word.

At a fixed history let
$R_{s:J}=(e^{\zeta_s/2} S_s)\cdots(e^{\zeta_{J-1}/2} S_{J-1})$.
Equations (2)–(3) apply by A/occupied_readings (1) on actual
centered words. At real data let $T_s$ be (1) integrated against
the **unmarked**, uncompensated ket density $\mathcal H_s^B$,
including all remaining tag laws and Haar. Write $T_J=z_1$.
By (3)–(4) and normalization of the conditional likelihoods,
$$
 \begin{aligned}
  0\le T_j&\le L^{-1}e^{\zeta_j}T_{j+1},\\
  z_1&\ge L^{J-s} \exp\left(-\sum_{j=s}^{J-1}\zeta_j\right) T_s .
 \end{aligned}                                                     \tag{5}
$$
For the first inequality one holds the entire history through
$j+1$ and applies (4) to $R_{j+1:J}u$ for every possible next
sample, then integrates that sample. The matrix and the sampled
likelihood may be dependent. Zero or nonminimal histories give
zero on both sides. Thus there is no inference of a pure-state
representation of an integrated ket.

This comparison is one-sided. In particular $T_s$ is **not**
a substitution for the microscopic denominator and is not an
independent mass calibration. The physical coefficient is always
$z_1=[m]Z_{B,m}$. A complex displacement can be used in $T_s$
by linearity on kets with the continued factors on both columns.
No norm-square identity for a complex history is needed.

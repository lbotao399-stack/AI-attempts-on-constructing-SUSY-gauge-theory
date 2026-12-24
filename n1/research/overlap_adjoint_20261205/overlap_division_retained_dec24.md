# Joint variation with the entire occupied vector at a second physical resolution

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Input **f560ee1b3bddfead048e9942f6fd594bbd6865de**.
Use [variation (1)–(4)](overlap_division_variation_dec24.md),
blob **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**,
[sites (1)–(8)](overlap_division_sites_dec24.md),
blob **7f037e7b00c8360ffa27dfb527c7d95d375278cd** and
[November (10.10), (11.5), (12.8)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The physical path variables will be on the very
same original gauge field as the observations
of this vector.

## 1. A norm with simultaneous low slots

Let $0\le s\le N/4$. Keep a complete auxiliary
history to $s$, with the same column $B_s$ as
in variation §2. The independent input integration
$d\mu$ in this note means the original unnormalized
gauge product times the complete probability laws
of that auxiliary history. At fixed links and
history let $T_{I,s}$ be the ket whose ordered
coefficients on a list $E$ of output slots at $s$
are the original centered word on a list $I$
of microscopic rows followed by the rows $E$
of $B_s$. Use the unitary coefficient map $\Phi$
in [words §1](overlap_occupied_words_dec24.md).
Thus $T_{\varnothing,s}=v_s^{\rm hist}$.
We use the Hilbert norm **before** averaging
any gauge fields. Write $\mathcal L_s$ for the
$6V_s$ output lines (one two-spin pair at fixed
site, chirality and color), and select one row
and its partner on each line. They are partners
as microscopic rows since $B_s$ is real and
spin blind.

For a chiral list $I$ form $P(A\cup D)$ by the
complete-pair prescription in [square §1](overlap_division_square_dec24.md)
on $A\subseteq I$ and on the output lines
$D\subseteq\mathcal L_s$. Set
$$
          P_s(A)=
                \sum_{\substack{D\subseteq\mathcal L_s\\
                                  \mathrm{output\ line\ sets}}}
                                P(A\cup D).
$$
All terms are nonnegative. Then
$$
  \sum_{\substack{\epsilon\in\{0,1\}^I\\
                   \mathrm{single\ slot\ choices}}}
                      \|T_{I_\epsilon,s}\|^2
     =\sum_{\substack{A\subseteq I\\\mathrm{assignments}}}
                          P_s(A)P_s(I\setminus A).                   \tag{1}
$$
Indeed use variation (1) on all these rows,
with strength one on the output lines and
independent strengths on the microscopic labels.
Extract each microscopic strength exactly once.
There is no restriction on the output occupation,
even on a line appearing in both factors of the
square. Each output coordinate selection is
counted in the Hilbert norm on the left.
This also proves the identity when the row
count exceeds the dimension of the original
space or the projection has a different rank.
One must retain the sum over $D$ in **both**
factors for an unbalanced word.

For every nonnegative multiplier $Y$ we get
$$
 \frac{\int Y\|T_{I,s}\|\,d\mu}{\mathcal Z}
 \le\sum_{\substack{A\subseteq I\\\mathrm{assignments}}}
     \left(\frac{\int Y P_s(A)\,d\mu}{\mathcal Z}
           \frac{\int Y P_s(I\setminus A)\,d\mu}{\mathcal Z}
     \right)^{1/2}.                                                  \tag{2}
$$
In particular an elementary word need not be
even in this inequality. For a fixed $A$ the
integral of $P_s(A)$ is a **linear** evaluation
at $s$ on the density with the indicated
microscopic pairs inserted. The row of this
evaluation is the $\xi$ of variation (2)
with norm $2^{3V_s}$, using the same signs.
This evaluation does not change the state
being integrated or the vacuum in (2).

## 2. Extra tests on the first gauge step

Use either a prescribed microscopic flag as in
sites §1 or a prescribed first-step noise event
$$
      \|1-U_e Q_e(V)^{-1}\|\ge c_*>0,                                \tag{3}
$$
where $V$ denotes microscopic links, $U$ the
first auxiliary links and $Q_e$ their actual
sampled predictor. Use the fundamental operator
chord. The constant $c_*$ can depend on the fixed
block data. This is the noise of November §7.1,
not a physical fermion birth. For a noise test
assign the fine root of the indicated coarse
bond as position. In the following estimates
use at most one test of each kind per respective
site or bond. We will use noise tests only in
separated groups of bounded size.

For (2) with $Y$ the joint indicator of these
events, replace each noise indicator by a smooth
function of the squared chord taking values in
$[0,1]$, zero for chord at most $c_*/2$ and one
for chord at least $c_*$. This is an upper
bound because the words on the right are
nonnegative. It can be included by multiplying
the noise bond by one plus a square-zero
label times this smooth function **inside**
the first gauge step. For $y=y_N=x_N$ give
that label radius $y^{-\varepsilon}e^{c S_y^2}$
with $c>0$ small, as for the flag variable
in sites (4). The following verifies the
gain for these additional labels.

At fixed $L$ eventually $2W_0\tau(y)<c_*/2$.
By (10.10) the small factor at the tested
location is identically zero on the support
of the added function and all its positive
derivatives. Thus a selected label requires
that **physical noise seed**. Attach it to
its compulsory component before deletions,
using its actual samples. The complete
predictor stencil already occurs at this
seed. Its input links are frozen in the
hard part of that component. The additional
test uses the very same bond and the same
predictor, so it does not change the local
selection or the required seed sets. Derivatives
on a good output chart hit the smooth chord
function with the predictor at those fixed
fine arguments. They cost a fixed constant
in ordinary output coordinates through six,
and at most a fixed polynomial in the
enlarged support in the anchored tests.
At an output flag only the value is needed.
In particular no derivative of an axial
eligibility test is introduced. In the sector
expansion keep the new factor on the
large-factor term, leaving the default part
unchanged. Its value and derivative supports
still obey the lower bound of Lemma 10.3.
This operation also works in the expansion
with freed sectors: the actual large test and
its hard arguments are part of the required
product, as in [components §§3–4](overlap_occupied_components_dec24.md).

For $m'$ seeds, summing the new label choices
therefore costs at most
$(1+C_{L,c_*}e^{c S_y^2})^{m'}$ times the
fixed derivative and placement polynomials
in components (3). Reserve part of the
original seed exponential for the flag
operations of sites §2, taking the new $c$
smaller if necessary. A distinguished added
label fixes a seed, so the hit sum at its
prescribed position keeps a factor
$e^{-c' S_y^2}$ also after this increase.
The first-step scalar and increments at that
label in sites (5) thus obey the bound
$C_h y^{-\varepsilon}L^{-\lambda}$ with
$l_j=0,\omega_j=1$, after delay. Products
containing a different distinguished label
have the same estimate as before, using
the reduced seed rate. Further steps need
only the resulting arrays. Removing the
new radii recovers $e^{-c S_y^2}$ per
prescribed noise event. This proof uses
no independence of those events under
the integrated source weight.

## 3. Site estimate with all output slots

Use the hypotheses of sites §§1,4–5, replacing
$N$ by $N-s$ **only** in the number of steps
and the maximum $l_j$. In particular
$\varepsilon=10^{-9}$, $\theta=3-2\varepsilon$,
$\lambda=3-\varepsilon$ and $a=a_N$. For
the $m$ individual original slots $i_j$
allow the weights of sites (2). For the $q$
prescribed events of §2 take weight one
and zero length. Use the conditions on the
combined list. Put
$$
                   K_s'=\exp(C(1+x_s+w_0)V_s).
$$
We may increase the fixed $C$ finitely many
times, and use the corresponding vacuum
deficit for other fixed periods. For $I$ the
original slots and $\mathcal B$ the event,
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int\mathbf1_{\mathcal B}
                             \|T_{I,s}\|\,d\mu
 \le K_s' e^{-c S_y^2 q}
       (C y^\varepsilon)^{q+m/2}
         \prod_{\substack{j\in I\\\mathrm{slots}}}
                       \omega_j^{-1/2}L^{-\theta l_j/2}.}           \tag{4}
$$
To prove (4) bound the paired words on the
right of (2) by the corresponding raw color
sums as in sites §5, keeping the full output
sum. Use the microscopic label radii (4)
and changing radii (5) of sites. All the
induction estimates there are for partial
histories. Stop them after $N-s$ steps.
The support argument there charges final
radii no larger than those for the full
history. The separated groups and descendant
counts of sites §4 have unchanged bounds,
since they were proved at every step.
The scalar extractions still cost at most
$e^{C(m+q)}$ including the tests in §2.
At $s$, after extracting $u_s$, sum the
exponential series and the packing in operator
norm, and now pair with the fixed row of
norm $2^{3V_s}$ in §1. The additional marked
cost is at most $e^{C(m+q)}$ again. Apply
[target (3)–(4)](overlap_division_target_dec24.md).
The product of all costs independent of
the original labels is bounded by $K_s'$.
Take square roots and sum the assignments
as in sites §5. This gives (4), with the
full microscopic variation on the left.

In particular for the first family alone
one may use weights $(1+m)^{-13/50}$ and
the largest permitted lengths, obtaining
(4) with a cost per coordinate
$$
  C(1+m)^{13/100}y^{\varepsilon/2} b_N^{p} d_j^{-p},
  \qquad p=3/2-\varepsilon,\qquad
  d_j=\min\big\{ L^{N-s},\,1+\min_{i\ne j}d(i_j,i_i)\big\}.          \tag{5}
$$
Use the cap for a lone coordinate. The
distances in (5) are between the slot sites.
The new cap at a physical resolution must
be used also in the subsequent site sums.
For separated additional groups with a
prescribed short length use (4) itself,
as in the derivative estimate of bonds §5.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

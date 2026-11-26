# Finite-range whitening of the complete averaged Wilson law

24 November 2026. Author: GPT-6 Astra Pro, response-pair research agent.
Human operator: Li Botao. Task 27. **Reviewed actual-law construction.**
See the separately attributed AI
[finite-change review](../extraction/finite_whitening_independent_review.md)
and [curved-moment review](../integration/curved_compact_marginals_independent_review.md).

The purpose is to verify every structural hypothesis of
[the exact replica lemma](replica_swap_percolation.md), on the first actual
averaged Wilson block. The principal logarithm domain is retained as a hard
finite-support factor; its image is not asserted to be a product domain.

## 1. Actual inputs and uniform domain

Use all 244 nonforest links per side-three cell, the complete fine lifted
Pfaffian, the stated temporal spin sign, and the normalized 81-path kernel.
The coarse field ranges over the intrinsic small-curvature family, with
arbitrary flat holonomies, in
[curved_relative_stability.md](../integration/curved_relative_stability.md).
The mass interval is \(|m|\le1/2592\). Its complete stationary coordinate
is denoted by \(v\), and its dimensionless lifted action by \(\mathcal H\).
The gauge action including the complete kernel is \(\mathcal S\), so

\[
 \mathcal H=\mathcal S-g^2\log\mathcal W_f,\qquad
 c\sum_e|u_e-v_e|^2\le\mathcal H(u)-\mathcal H(v)
      \le C\sum_e|u_e-v_e|^2,
 \quad c=\frac1{30672\pi^2},\quad C=\frac{217}{18}+c.          \tag{1}
\]

Retain that note's entire positive curvature/coupling rectangle. Impose
also \(g^2A_2\le c\), where \(A_2\) is its complete fine-Pfaffian
Hessian bound. The stationary coordinate obeys
\(\max_{e,a}|v_e^a|\le\rho\), where \(\rho=1/1920\).

For the moment input use
[the uniform curved Ruelle result](../integration/curved_compact_marginals.md).
The exact scaled variables \(z=(u-v)/g\)
obey, for every specified set of nonforest links,

\[
 \mathbb E\exp\left[t_0\sum_{e\in K}|z_e|^2\right]
     \le B^{|K|},\qquad
 t_0=\frac1{122688\pi^2},\qquad B\ge1.                       \tag{2}
\]

Here \(B\) is the common constant supplied there, not a constant permitted
to depend on volume or the particular coarse field. Equation (2) includes
the full normalized compact integral and its fine Pfaffian. Its independent
review is linked above; it is not inferred
from a good-region partition function.

Finally let \(a,s,J>0\) be the complete compact coefficient exponent,
additive Pauli-coordinate radius, and scalar rooted bound for
\(\log\mathcal W_f=\sum_Y F_Y\) from
[global_compact_inverse_logarithm.md](../compact/global_compact_inverse_logarithm.md).
Atoms are chosen real on real fields. Their supports are connected sets of
fine sites, including both endpoints of every link on which they depend.
In particular,

\[
 \sup_x\sum_{Y\ni x}e^{a|Y|}\|F_Y\|_s\le J.                \tag{3}
\]

All norms take the supremum over the entire compact center, not merely
over one selected chart. Additive fluctuations about a real \(v\) are
covered by that note's Duhamel argument.

## 2. The positive finite-range matrix used in the change of variables

Take the actual gauge Hessian at the complete stationary coordinate:

\[
 H=\mathcal S''(v).
\]

It is not the entire lifted Hessian. Differentiating (1) at its interior
minimum and using \(g^2\|\nabla^2\log\mathcal W_f\|\le c\) gives

\[
 c\mathbf1\le H\le(2C+c)\mathbf1<32\mathbf1.                \tag{4}
\]

Every Wilson plaquette and every actual normalized averaging kernel has
finite gauge-variable support. Thus \(H\) has finite range; \(R_0=20\)
in the periodic fine link metric is a conservative bound. For definiteness
this metric is fine periodic vertex distance between initial vertices,
plus one when two different link directions have the same initial vertex;
equivalently use the graph joining incident link types and neighboring
initial vertices. Enlarging \(R_0\) to twenty covers either convention.
A radius-\(R\) link ball has at most

\[
                         b(R)=4(2\lceil R\rceil+3)^4        \tag{5}
\]

sites. Periodization can only reduce this cover count. Matrices below have
complete three-by-three real color blocks. The weighted norm is the larger
of their block row and column sums with weight \(e^{\eta\operatorname{dist}}\).

Set

\[
 q=1-c/32,\quad \eta=-\frac{\log q}{2R_0},\quad
 P=\mathbf1-H/32,
 \quad
 T_N=\frac1{\sqrt{32}}\sum_{n=0}^N
                   \frac{\binom{2n}{n}}{4^n}P^n .           \tag{6}
\]

All eigenvalues of \(P\) belong to \([0,q]\). Every coefficient in this
finite polynomial is positive, so \(T_N\ge1/\sqrt{32}\) and the change
is invertible for every volume. Its range is at most \(R_N=NR_0\).
The infinite series is exactly \(T=H^{-1/2}\). A block of \(P^n\) has norm
at most \(q^n\) and vanishes beyond \(nR_0\). Define the explicit constants

\[
\begin{split}
 B_T&=\frac{4(2R_0+3)^4}{\sqrt{32}}
       \frac{1+11\sqrt q+11q+q^{3/2}}{(1-\sqrt q)^5},\\
 B_H&=32b(R_0)e^{\eta R_0},\qquad B_R=B_HB_T,\qquad A=2B_R,\\
 \epsilon_N&=B_T(N+2)^4q^{(N+1)/2}.
\end{split}                                                \tag{7}
\]

The identity \(\sum_{n\ge0}(n+1)^4r^n=(1+11r+11r^2+r^3)/(1-r)^5\)
and \((N+2+k)^4\le(N+2)^4(k+1)^4\) imply

\[
 \|T\|_\eta,\|T_N\|_\eta\le B_T,\qquad
 \|T-T_N\|_\eta\le\epsilon_N,
 \qquad\|H^{1/2}\|_\eta\le B_R.                            \tag{8}
\]

If \(B_R\epsilon_N\le1/2\), the actual inverse finite-polynomial change
has the bound

\[
 \|T_N^{-1}\|_\eta\le2B_R=A,
 \qquad \|T_NHT_N-\mathbf1\|_\eta
                  \le2B_HB_T\epsilon_N.                    \tag{9}
\]

The inverse is estimated by the convergent series for

\[
 T_N^{-1}=[\mathbf1-H^{1/2}(T-T_N)]^{-1}H^{1/2}.
\]

No approximation is made to the action or integration measure: \(T_N\)
will be used as the exact invertible change, and the complete residual
quadratic in (9) remains in the interaction.

## 3. Noncircular choice of fixed radii and cutoffs

Choose

\[
 \kappa=\min\{\eta/8,a/16\}>0.
\]

For each positive integer \(N\), first set \(R_N=NR_0\),

\[
\begin{split}
 b_N&=b(R_N+2),\\
 L_N&=\max\left\{1,\left\lceil\frac2a
       \log\left(\frac{1024J b_N^2e^{2\kappa(R_N+2)}}a\right)
                                       \right\rceil\right\},\\
 L_N^{\rm short}&=\max\{162,L_N\},\\
 D_N&=2R_N+2L_N^{\rm short}+R_0+4,\qquad n_N=b(D_N),\\
 r_N^2&=1+\frac{A^2}{t_0}
             [\log(32B n_N^2)+2\kappa D_N].
\end{split}                                                \tag{10}
\]

These choices are made using input constants only, before \(g\) or the
volume. Take the least positive integer satisfying

\[
 B_R\epsilon_N\le\frac12,
 \qquad 8r_N^2B_HB_T\epsilon_N\le\frac1{16}.                 \tag{11}
\]

Such an integer exists: \(L_N\) and \(D_N\) are bounded by a fixed linear
function of \(N\) plus a fixed multiple of \(\log(N+2)\); thus \(r_N^2\)
has the same upper growth bound, whereas \(\epsilon_N\) is a fourth-degree
polynomial times \(q^{N/2}\), with \(0<q<1\). All subsequent constants use
this one fixed integer. They are not adjusted with the lattice volume.

In the remainder write \(r=r_N\) and retain the full finite matrix \(T_N\).
Make the exact change on every integrated link coordinate,

\[
                         u=v+gT_N\phi .                    \tag{12}
\]

Equation (2), (9), and the weighted Hölder lemma imply

\[
 \mathbb P(|\phi_i|>r\text{ for all }i\in K)
       \le p^{|K|},\qquad p=B e^{-t_0r^2/A^2}.
\]

By (10), balls of radius \(D_N\) about bad sites contribute at most

\[
                  2p n_N(n_N-1)e^{2\kappa D_N}\le1/16       \tag{13}
\]

to the replica criterion. This is an actual normalized marginal bound
after (12), not an assertion that its compact domain is a product.

## 4. Every exact factor after the change

Relative to the product standard three-dimensional Gaussian in \(\phi\),
retain all of the following factors:

1. The complete residual quadratic
   \(\tfrac12\phi^T(T_NHT_N-\mathbf1)\phi\).
2. The complete gauge Taylor remainders of degree at least three, one for
   every original Wilson plaquette and normalized averaging kernel.
3. The exact linear Taylor term
   \(g^{-1}\mathcal S'(v)T_N\phi\), as singleton \(\phi\)-factors. It is
   retained; it need not vanish because \(v\) includes the fine Pfaffian.
4. Every complete fine-Pfaffian atom. For \(|Y|\le L_N\), subtract its
   value at the mean only into the scalar normalization. For \(|Y|>L_N\)
   keep the whole atom, without any Taylor truncation.
5. For every original nonforest link, the exact Haar-density and domain
   factor

\[
 \frac{J(v_e+g(T_N\phi)_e)}{J(v_e)}
   \mathbf1_{|v_e+g(T_N\phi)_e|\le2\pi},
 \qquad J(w)=\left[\frac{\sin(|w|/2)}{|w|/2}\right]^2.        \tag{14}
\]

The last factor depends on a radius-\(R_N\) set of \(\phi\)-sites, so its
hard boundary is local in the precise finite-support sense required by
the replica lemma. The zero set is retained. No value of a compact link
or color component has been omitted. Constants outside the probability
normalization include the original \(K_0^{4V_c}\), the full classical
factor, \(g^{3N_f}\det T_N\), the Haar constants

\[
                       \prod_e J(v_e)/(16\pi^2),
\]

the standard Gaussian factor \((2\pi)^{3N_f/2}\), and exactly the constant
Pfaffian atoms extracted in item 4. The unextracted atoms stay inside.
The original forest Haar variables keep their independent unit factors.

## 5. Long compact-Pfaffian supports are uniformly small bonds

After (12), a scalar atom on a connected fine support \(Y\) depends on
a set of \(\phi\)-sites in its \(R_N+2\) neighborhood. Its size is at most

\[
                         4b_N|Y|,
\]

and its diameter is at most \(|Y|+2(R_N+2)\). At a fixed \(\phi\)-root,
at most \(b_N\) possible fine roots need to be summed. Therefore (3),

\[
 |Y|e^{\kappa|Y|}e^{-a|Y|}
                  \le\frac4a e^{-a|Y|/2},
\]

and the global bond bound \(q_X\le4\|F_Y\|_s\) give

\[
 \mathcal S_\kappa^{\rm long}
 \le\frac{64}{a}b_N^2e^{2\kappa(R_N+2)}J e^{-aL_N/2}
 \le\frac1{16}.                                           \tag{15}
\]

This estimate is uniform on every hybrid real configuration because
exponentials of arbitrary real Pauli coordinates are still compact links.
The hard Haar/domain factors remain separate. In particular, no analytic
continuation of a principal logarithm outside its ball is used.

## 6. Short good supports

Every short interaction support containing a fixed \(\phi\)-site is
contained in its radius-\(D_N\) ball. A quadratic residual has range at
most \(2R_N+R_0\). A plaquette or kernel support has at most 162 fine
sites. A short fine-Pfaffian support has at most \(L_N\) fine sites.
The radius and cardinality estimates in (10) cover their unions.

On a hybrid configuration whose involved \(\phi\)-sites all obey

\[
                              |\phi_i|\le r,                \tag{16}
\]

the increment of each underlying link has Euclidean norm at most

\[
                             t=gB_T r.
\]

Require \(t\le\min\{\rho,s/2\}\). Then (14) never vanishes on such a
support, and all its arguments lie strictly within the original compact
chart. The following rooted majorants are sufficient before neighborhood
enlargement:

\[
\begin{array}{c|c}
\text{complete factor} & \text{rooted absolute good-support majorant}\\ \hline
\text{gauge remainders divided by }g^2
       & C_G gB_T^3r^3,\quad C_G=7000+2\rho^{-3}\\
\text{Haar logarithm differences} &16gB_T r\\
\text{short fine-Pfaffian differences} &(gB_T r/s)J .
\end{array}                                                \tag{17}
\]

For the first row, a Wilson plaquette's complete third derivative on the
enlarged small chart is at most 1728, paying the four-link word and all
three Pauli directions. Its Taylor remainder is bounded by \(288t^3\).
At most 24 plaquettes have a specified fine site in their support.
For a normalized kernel, the complete analytic bound at radius \(4\rho\)
is less than one, as in the relative-stability proof. At radius \(2\rho\)
its third derivative is at most \(3/(4\rho^3)\), hence its remainder at
most \(t^3/(8\rho^3)\). At most eight kernel supports meet a cell and
therefore a specified fine site. Thus \(6912+\rho^{-3}<C_G\) suffices.
All normalized denominators are present in this derivative calculation.

For the Haar row, on the displayed chart \(|\nabla\log J|\le1\).
One can check this from

\[
 \frac1x-\cot x=
   \frac{\int_0^x t\sin t\,dt}{x\sin x}\le\frac23x,
                    \qquad0\le x\le1/2.
\]

There are at most eight incident oriented links at a fine root; the factor
sixteen is conservative. For the last row, each atom's complete nonconstant
coefficient sum at radius \(t\le s\) is at most \(t/s\) times its radius-\(s\)
coefficient norm. The constant term was retained outside the integral.

Let

\[
 F_N=16 b_N^2 L_N^{\rm short}e^{\kappa D_N},\qquad
 G_N=C_G B_T^3r^3+16B_T r+(B_T r/s)J .                       \tag{18}
\]

The root enlargement, size, and diameter counts used for (15) give

\[
 \mathcal S_\kappa^{\rm short,nonquadratic}\le F_NG_N g.
\]

It is enough to shrink the already declared coupling rectangle by

\[
 \boxed{0<g\le\min\left\{
       \frac{\rho}{B_T r},\frac{s}{2B_T r},
                              \frac1{16F_NG_N}\right\}.}    \tag{19}
\]

For the complete residual quadratic, its pair-atom oscillations and (9)
give

\[
 \mathcal S_\kappa^{\rm quadratic}
 \le4r^2\|T_NHT_N-\mathbf1\|_\eta
 \le8r^2B_HB_T\epsilon_N\le1/16.                            \tag{20}
\]

The singleton exact linear terms have \(|X|-1=0\), hence introduce no
connection at all. Combining (13), (15), (19), and (20) yields

\[
                         \boxed{\mathcal S_\kappa\le1/4.}  \tag{21}
\]

## 7. Reviewed scope

Every choice in (6)--(20) is made in a fixed order from volume-independent
input constants. The final coupling interval is strictly positive. The
representation is the actual full compact lifted law, including all its
Haar boundaries, normalized averaging denominators and fine Majorana
degrees. The independent reviews check the input curved moment estimate
(2), the exact replica lemma, and the support/constant accounting here.
Equation (21) and the replica lemma give full compact response-pair
separation. They do not identify the lifted scalar law with
the physical source-free marginal after the retained Majorana integral.

# Exact compact rough insertions over one complete Gaussian

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This note gives the exact many-region identity needed by a Gaussian
connected expansion. It retains the full compact bad integrals, every
fine Majorana coordinate and source, and the actual scalar normalization.
The Gaussian variables placed inside a rough region are auxiliary
integration variables; their integrals cancel explicitly. No conditional
bad/good quotient is used.

The scalar input is the exact positive decomposition in
[positive_cut_decomposition.md](../../stage40_20261124/compact/positive_cut_decomposition.md)
or its actual curved, saddle-centered version in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md).
All curved assertions use that note's displayed curvature and saddle
conditions. The global connected fine-density input is
[global_compact_majorana_atoms.md](../extraction/global_compact_majorana_atoms.md).
It is the function-level version of the complete inverse and logarithm
construction, not a truncation in fermion degree.

The conclusions here concern a fixed real admissible coarse field at
the first Wilson step. The connected coarse-background dependence of the
actual saddle must still be included when applying a joint analytic
coarse-field norm.

## 1. The positive action and its complete Hessian

There are 244 nonforest fine links and 732 real coordinates in each
coarse cell. Write \(u_e\) for the principal relative Lie-algebra
coordinate about the actual reference link and, in a good cell, put
\(u_e=g\phi_e\). Its domain is \(|u_e|\le 2\pi\), up to the
Haar-null ambiguity at the boundary. All of this compact domain is kept.

The positive centered action has the exact form

\[
 S(u)=2h\sum_e\|1-e^{iu_e\cdot\sigma/2}\|^2+\sum_A S_A(u_A),
 \qquad S_A\ge0,\quad S_A(0)=0,\quad \nabla S_A(0)=0.
 \tag{1}
\]

Here \(A\) labels the full connected cell support of a non-on-site
positive summand. Each support lies in the maximum-coordinate one-cell
neighborhood of any of its cells. The actual constants are

\[
 \begin{array}{c|c|c}
 &h&\text{complete vacuum Hessian upper bound}\\ \hline
 \text{identity coarse field}&1/3408&217/9\\
 \text{admissible curved field at its actual saddle}&1/6816&25 .
 \end{array}
 \tag{2}
\]

Let \(H_A=S_A''(0)\). Every \(H_A\) is positive semidefinite. The
complete real Hessian, with every gauge coordinate present, is

\[
 H=h\mathbf1+\sum_A H_A,\qquad h\mathbf1\le H\le25\mathbf1 .
 \tag{3}
\]

Only the convenient common upper bound 25 is used below. The complete
normalized real Gaussian with covariance \(H^{-1}\) is denoted by
\(\gamma_H\). Its physical Gaussian integral includes the vacuum Haar
density:

\[
 Z_H=\int_{\mathbb R^{732|\Lambda|}}
       \prod_e\frac{g^3\,d\phi_e}{16\pi^2}\,
       e^{-\phi^TH\phi/2}.
 \tag{4}
\]

The constant factor in this measure cancels when forming
\(\gamma_H\). The corresponding on-site integral for one whole cell is
the explicit positive number

\[
 Z_{\rm site}
 =\left[
   \frac{g^3}{16\pi^2}\left(\frac{2\pi}{h}\right)^{3/2}
   \right]^{244}.
 \tag{5}
\]

## 2. The exact partition into compact bad cells

Use the same good cutoff as the preceding estimates:
\(R=g^{-1/8}\). A cell is good when all of its 244 coordinates satisfy
\(|u_e|\le gR\); it is bad otherwise. These two measurable sets partition
its full compact domain. For a specified bad-cell set \(D\), all cells
of \(G=\Lambda\setminus D\) are required to be good.

Join two bad cells when their maximum-coordinate distance is at most
two, and take the connected components \(D_i\) of this graph. Their
one-cell collars \(J_i\) are disjoint, and

\[
 |J_i|\le81|D_i|.
 \tag{6}
\]

Every non-on-site positive atom meeting \(D\) meets exactly one \(D_i\).
Define its complete removed Hessian and its exact restored compact
action by

\[
 V_i=\sum_{A:A\cap D_i\ne\varnothing}H_A,\qquad
 T_i=\sum_{A:A\cap D_i\ne\varnothing}S_A .
 \tag{7}
\]

The sums contain each atom once. They satisfy \(V_i\ge0\), \(T_i\ge0\);
both are supported in \(J_i\). With \(V_D=\sum_iV_i\), the exact cut
identity for the quadratic matrices is

\[
 H-V_D=H_G^{\rm cut}\oplus h\mathbf1_D,\qquad
 H-V_D\ge h\mathbf1.
 \tag{8}
\]

The scalar identity is equally exact:

\[
 S(u)=S_G^{\rm cut}(u_G)
       +2h\sum_{e\in D}\|1-e^{iu_e\cdot\sigma/2}\|^2
       +\sum_iT_i(u_{D_i},u_{J_i\setminus D_i}).
 \tag{9}
\]

Thus the factor \(e^{\phi^TV_D\phi/2}\) removes precisely the
quadratic terms deleted by this cut. It does not replace the compact
restoration factor \(e^{-\sum_iT_i/g^2}\), which remains inside the
compact integral.

## 3. The full fine-density decomposition used in the identity

Keep the full normalized positive fine Pfaffian and the exact quadratic
polynomial in the retained and original Majorana sources. At the fixed
real reference field their central source polynomial is retained
separately. The global inverse/logarithm construction supplies the exact
variation as a norm-convergent sum of connected function atoms

\[
 \mathcal F(U;\chi,\eta)=\sum_Y\mathcal F_Y(U_Y;\chi,\eta),
 \qquad \mathcal F_Y(U_*;\chi,\eta)=0.
 \tag{10}
\]

Each atom is a function on its entire real compact gauge domain. Its
support includes all gauge and source locations occurring in it. A
coefficient of any source degree is kept with its original coefficient.
The scalar part is the actual logarithm of the fine Pfaffian ratio,
whose branch is fixed by its positivity on real compact fields.

For later estimates take a **coefficientwise compact supremum
envelope**. For each scalar Taylor/Grassmann coefficient, take its
supremum over its real compact gauge and forest-Haar variables first;
then sum these scalar suprema with the declared coefficient weights.
Denote this envelope norm by \(\|\mathcal F_Y\|_{\rm env}\). This order
of operations is stronger than the supremum of the pointwise
coefficient norm. Take the input connected bound at exponent \(4a>0\):

\[
 \sup_x\sum_{Y\ni x}e^{4a|Y|}
       \|\mathcal F_Y\|_{\rm env}
       \le9B .
 \tag{11}
\]

Here \(x,Y\) are fine sites and the coefficient norm is the declared
complete absolute Taylor/Grassmann coefficient norm at positive
retained and original source radii. The constant \(B\) is exactly
equation (18) of
[global_compact_majorana_atoms.md](../extraction/global_compact_majorana_atoms.md),
using that note's stronger coefficientwise inverse bounds, and is
evaluated with enough support-exponent reserve. Its fixed finite power
is chosen with the row-support count
\((32N+1)^4q^N\le1/32\), and its finite-polynomial budget uses
\[
 \frac{33^4}{\lambda}
       \frac{1+11q+11q^2+q^3}{(1-q)^5}.
\]
The symbols \(N,q,\lambda\) here are the parameters of that input
inverse theorem, not the one-cell bad bound \(q_0(g)\) below.
The older pointwise matrix-row estimate cannot be substituted for this
stronger coefficientwise envelope. Equation (11) follows
from one fixed finite-range power construction for the fine inverse,
followed by the exact path from \(U_*\) to \(U\); it is not a claim that
a moving Taylor center has supplied global functions. The complete
crossing budget \(4608\) is replaced by at most \(41472=9\cdot4608\)
on that compact path. On the GOOD coefficient ball of radius \(r\),
the corresponding variation bound is \(3rB\).

Equations (15)–(19) of that global atom theorem supply (10)–(11).
The exact scalar normalization and the central source polynomial are
given in its equation (22).

The remaining forest-gauge Haar variables may be kept as parameters
throughout. Their original product Haar integration is a contraction
in this coefficient norm and is performed on the entire resulting
expression. A source-dependent central factor is not pulled out of
that integration when it still depends on these variables.

## 4. Good factors and the integrated compact insertion

The exact relative Haar Jacobian of one link is

\[
 j(u)=
 \left(\frac{\sin(|u|/2)}{|u|/2}\right)^2,\qquad
 j(0)=1,\qquad0\le j(u)\le1 .
 \tag{12}
\]

For a good cell \(x\), its complete on-site factor over the Gaussian
is

\[
 t_x(\phi_x)=
 \mathbf1_{\{\max_{e\in x}|\phi_e|\le R\}}
 \prod_{e\in x}j(g\phi_e)
 \exp\!\left[
 -\frac{2h}{g^2}\sum_{e\in x}
       \|1-e^{ig\phi_e\cdot\sigma/2}\|^2
 +\frac h2\sum_{e\in x}|\phi_e|^2\right].
 \tag{13}
\]

For a non-on-site scalar atom contained in good cells, use

\[
 t_A(\phi_A)=
 \exp\!\left[-S_A(g\phi_A)/g^2+\phi^TH_A\phi/2\right].
 \tag{14}
\]

It may be set to one when a coordinate of its support is outside the
good balls: the product of the good cell factors already vanishes
there. The same convention may be used for a good fine-density atom
\(e^{\mathcal F_Y(g\phi_Y)}\). Such extensions only specify auxiliary
functions on the full Gaussian space; the exact compact integrand on
its original domain is unchanged.

Let \(\mathcal B_D\) require that every cell of \(D\) is bad, with
every one of its link variables still integrated over its full
principal compact domain. Define the actual compact insertion by

\[
\begin{split}
 \mathcal A_D(\phi_G)
 ={}&Z_{\rm site}^{-|D|}
 \int_{\mathcal B_D}\prod_{e\in D}
             \frac{d u_e}{16\pi^2}\,j(u_e)\,
 e^{-\frac{2h}{g^2}\sum_{e\in D}
                         \|1-e^{iu_e\cdot\sigma/2}\|^2}\\
 &\quad{}\times e^{-\sum_iT_i(u_D,g\phi_G)/g^2}
     \exp\!\left[
       \sum_{Y:Y\cap D\ne\varnothing}
           \mathcal F_Y(U_D,U_*(e^{ig\phi})_G;\chi,\eta)
          \right].
\end{split}
\tag{15}
\]

In the support-incidence condition, \(D\) means its full set of fine
sites, so it has \(81|D|\) such sites. An atom depending on a bad
link has its endpoint support meeting this set. Assigning an additional
incident atom to (15) is also harmless because the complementary sum
uses the very same incidence convention.

The entire incidence exponential remains inside the compact integral.
An atom meeting two different bad components is not factored between
their integrals. Section 7 describes the exact grouping that permits
factorization only after all such full supports have been joined.

The insertion is needed only when all variables of \(G\) are good.
After a finite support has been assigned to a term of (15), it can
be extended by zero if any of its exterior good coordinates leaves
its ball. This bounded measurable extension is compatible with the
Gaussian smoothing theorem and does not require differentiating a
hard boundary.

## 5. The exact Gaussian identity and its normalizers

First omit only the original explicit scalar factor at \(U_*\) and its
central source polynomial; both are put back unchanged at the end.
Denote the resulting complete compact integral by \(\mathcal Z\).
For a specified \(D\), its exact contribution obeys

\[
\begin{split}
 \frac{\mathcal Z_D}{Z_H}
 =\mathbb E_{\gamma_H}\Bigg[
   e^{\phi^TV_D\phi/2}\,\mathcal A_D(\phi_G)
   \prod_{x\in G}t_x(\phi_x)
   \prod_{A:A\cap D=\varnothing}t_A(\phi_A)\\
   {}\times
   \exp\!\left(
      \sum_{Y:Y\cap D=\varnothing}
           \mathcal F_Y(U_*(e^{ig\phi})_Y;\chi,\eta)
       \right)\Bigg].
\end{split}
\tag{16}
\]

To check every normalization, multiply (16) by (4). Equations (8) and
(13)–(14) cancel all quadratic terms on \(G\), leaving its actual
positive cut action, exact Haar Jacobian, and good restriction.
The remaining dummy coordinates on \(D\) have integrand
\(\exp[-h\sum_{e\in D}|\phi_e|^2/2]\). Their complete integral, with
the factors \(g^3/(16\pi^2)\), is exactly
\(Z_{\rm site}^{|D|}\), canceling the denominator in (15). Equation
(9) then restores the entire action. The two support sums of (10)
partition its complete atoms, and therefore restore the full fine
Pfaffian and all source terms. This proves (16) without an inequality.

Finally, the exact good/bad partition gives

\[
 \boxed{\displaystyle
 \frac{\mathcal Z}{Z_H}
       =\sum_{D\subseteq\Lambda}\frac{\mathcal Z_D}{Z_H}.}
 \tag{17}
\]

The \(D=\varnothing\) term is the actual full GOOD integral with all
its original factors. In a physical normalized generating function,
the denominator is the source-free value of the entire right side
of (17), not the Gaussian integral or the \(D=\varnothing\) term.
In an unnormalized block output, the original scalar vacuum factor,
\(Z_H\), and the central source factor are kept. Any remaining
forest-Haar integration acts on their complete expression.

## 6. A quantitative compact coefficient bound with exact Gaussian scaling

For \(|u|\le2\pi\),

\[
 \|1-e^{iu\cdot\sigma/2}\|^2
 =4\sin^2(|u|/4)\ge |u|^2/\pi^2.
 \tag{18}
\]

Each bad cell satisfies \(\sum_{e\in x}|u_e|^2>g^2R^2\).
Reserve half of the resulting on-site Gaussian exponent to pay that
condition. The product of the complete compact on-site integrals,
divided by (5), is at most

\[
\begin{split}
 &e^{-hR^2|D|/\pi^2}
 \left[
 \frac{\displaystyle\int_{\mathbb R^3}
             e^{-h|u|^2/(\pi^2g^2)}\,du}
      {\displaystyle\int_{\mathbb R^3}
             e^{-h|u|^2/(2g^2)}\,du}
       \right]^{244|D|}\\
 &\hspace{12mm}=
 \left[
   \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
             e^{-h g^{-1/4}/\pi^2}
 \right]^{|D|}.
\end{split}
\tag{19}
\]

Both one-link integrals include the same factor \(1/(16\pi^2)\);
it cancels in their ratio. Their factors \(g^3\) cancel exactly.
There is no factor depending on the exterior volume. Define the
displayed one-cell bound, only for the subsequent estimates, by

\[
 q_0(g)=
 \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
             e^{-h g^{-1/4}/\pi^2}.
 \tag{20}
\]

Every restoration factor in (15) is at most one. The complete sum of
incident fine atoms is bounded at the input support exponent by

\[
 \sum_{Y:Y\cap D\ne\varnothing}
 e^{4a|Y|}\|\mathcal F_Y\|_{\rm env}
 \le 9B\cdot81|D|=729B|D|.
 \tag{21}
\]

Thus the complete coefficient norm of (15) is at most
\(q_0(g)^{|D|}e^{729B|D|}\). All support labels can be kept in the
same calculation: adjoin the finite scalar collar
\(J=\bigcup_iJ_i\) and expand the incidence exponential into its
ordered atom lists with their exact \(1/k!\) coefficients. With
coarse-cell support cardinality, the weighted bound at exponent \(4a\)
is

\[
 \boxed{\displaystyle
 \sum_{\text{complete support-labelled terms of }\mathcal A_D}
 e^{4a|\mathrm{support}|}\,
       \|\text{term}\|_{\rm env}
 \le
 \left[q_0(g)\,e^{324a+729B}\right]^{|D|}.}
 \tag{22}
\]

Here \(|J|\le81|D|\) and \(4a|J|\le324a|D|\).
Passing from a fine support to its coarse-cell image cannot increase
its cardinality, so (11) supplies all the other weights in (22).
Equation (22) uses the full absolute coefficient sum and does not
leave higher source degrees unestimated.

The output in (22) is written on whole coarse-cell supports, which
are the blocks of the Gaussian comparison. If a fine-site norm is
required, lifting such a support to its complete fine cells gives
at most 81 times as many sites. Thus exponent \(a\) on the resulting
coarse supports gives exponent \(a/81>0\) on their complete fine
lift. This explicit reserve must be used when comparing it with a
fine-site joint norm; the two support cardinalities are not identified.

In particular, for every complete labelled term and every one of its
scalar coefficients there is a nonnegative number \(b_{\rm coefficient}\)
such that
\[
 |\text{coefficient}(\phi_G)|\le b_{\rm coefficient},
 \qquad
 \sum_{\text{terms, coefficients}}
       e^{4a|\mathrm{support}|}\,
       (\text{coefficient weight})\,b_{\rm coefficient}
 \le [q_0(g)e^{324a+729B}]^{|D|}.
 \tag{22a}
\]
This follows by multiplying the coefficientwise input envelopes,
using the exact \(1/k!\), and applying the positive compact integral
to their scalar absolute values. Restoring the Gaussian cut ratio
then gives the individual bound
\[
 |\text{complete rough coefficient}(\phi)|
 \le b_{\rm coefficient}e^{\phi^TV_D\phi/2}.
 \tag{22b}
\]
Consequently the subsequent Gaussian Hölder estimate applies to
each coefficient before the declared absolute sum. No interchange
of an \(\ell^1\) coefficient sum with an \(L^p\) norm is assumed.

## 7. Exact many-component factorization after complete supports are joined

The incidence exponential in (15) has its exact absolutely convergent
expansion

\[
 \exp\!\left(\sum_{Y:Y\cap D\ne\varnothing}\mathcal F_Y\right)
 =
 \sum_{k=0}^{\infty}\frac1{k!}
 \sum_{\substack{Y_1,\ldots,Y_k\\Y_j\cap D\ne\varnothing}}
                    \prod_{j=1}^k\mathcal F_{Y_j}.
 \tag{23}
\]

All these density atoms have even total Grassmann degree, so their
products commute in the full even coefficient algebra. Each selected
atom is assigned to the first bad component it meets, using any fixed
ordering of the cells. Regrouping the ordered lists by their assigned
components produces the product of their exact \(1/k_i!\)
coefficients. It does not add a factorial.

For each component \(D_i\), start with \(J_i\) and adjoin the entire
supports of its assigned atoms. Join two such enlarged supports
when they intersect. Take the resulting connected components.
Only now perform the compact integrals on each resulting union of
bad components. Every compact variable on which an assigned atom
depends belongs to the same resulting union: if it depended on a
bad component outside that union, its full support would intersect
that component's collar and join them. The restored scalar actions
have this property already by (7).

Consequently the compact integral factors exactly between the final
disjoint enlarged supports. Each resulting rough activity retains:

1. its actual bad-cell core and all full compact integrals on it;
2. its connected enlarged support, including every source label;
3. the sum of its original positive matrices \(V_i\);
4. the dummy Gaussian factor
   \(\exp[\phi^T(\sum_iV_i)\phi/2]\).

No source-dependent or scalar normalizer is inserted in this grouping.
The remaining GOOD scalar and fine atoms are permitted precisely when
their original support avoids the union of the bad cores. They may
overlap the enlarged collars; that overlap is retained in the
subsequent Gaussian expansion. The full GOOD cell factors are
retained precisely outside the bad cores.

Thus (17) is an exact gas of such rough activities and the usual GOOD
local factors, with a common complete Gaussian. It is not yet a
claim that their Gaussian expectation has a convergent connected
logarithm. The required stability for the unbounded positive quadratic
factors is proved separately in
[positive_cut_gaussian_stability.md](../curved/positive_cut_gaussian_stability.md).
The support summation before that expectation is given in
[rough_support_summation.md](rough_support_summation.md).

## 8. Precise remaining use

The exact cut and compact normalization are now explicit. To obtain
the full C12 statement, the Gaussian connected construction must
combine (22), the positive-cut moment bound, all retained GOOD
activities, and their exact exclusions. Its forest and overlap
summations must stay in the same positive support and complete
source norm. The central source polynomial, physical scalar
normalization, coarse-background analyticity, and the actual
interacting-step input class must be retained when that theorem is
applied. None of those final implications is asserted by the identity
alone.

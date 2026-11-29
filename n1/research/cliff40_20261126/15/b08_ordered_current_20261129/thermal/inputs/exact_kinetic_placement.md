# Exact kinetic placement of the complete electric identity

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, PR 166; original Wilson--Majorana B08.3.
Immutable input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

## Statement and source conventions

The entire electric identity can be placed on the original kinetic
transfer without differentiating its polar unitary. This requires
retaining both transfer half-powers at every marked insertion and
transforming the leading link conjugations as well as the remainder.
The result is an exact identity with the original physical denominator.
It does not establish smallness of the differentiated-source columns.

Use the original complete canonical density and its source map, with

\[
M_g=(vF_m^{\mathrm{can}})^{1/2},\qquad
F_m^{\mathrm{can}}=(2\kappa)^{-6N^3}F_\kappa.
\tag{1}
\]

This is the canonical normalization proved in [1, equation (1)]. Its
complete source conversion cancels the original hopping factors; no
current-dependent rescaling is introduced. Before conversion a transfer
has factor `(2 kappa)^(-6N^3)` and a two-step mark has its square. The
one-density primitive after polar placement therefore has one such
factor. Equation (1) absorbs exactly that factor into both the density
and its complete source.

After the common polar change of presentation, write the same original
transfer as

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2}.
\tag{2}
\]

Every `T_(chi_a)` below is the original entire marked operator after
that same change. It is not obtained by conjugating only a selected
coefficient. The physical partition, trace, current norms, and all
readouts are unchanged. The original free spinor index `a` remains;
`b` is its contracted source spinor index. As in the input,
`e=(x,i)` and `b=(x-e_i,i)` denote outgoing and incoming bonds when
they occur as bond subscripts; that inherited bond notation is distinct
from a contracted spinor index.

The one-bond operator `partial_beta^(e) log K` is the derivative of
the logarithm of that central kinetic factor, with all other factors
fixed. Its full spectral action is the original kinetic score. It
commutes with K and the original Haar generators but is not moved
through a fermion-density/source insertion.

## 1. Exact boundary factors, including link insertions

Both polar products below mean their inherited bounded unitary
extensions. Their existence follows because `K^(1/2) M_g` and its
adjoint are injective with dense range [2, section 6]. The defining
polar factorization gives

\[
\begin{aligned}
&K^{1/2}M_g(M_gKM_g)^{-1/2}\,M_gK
 =T^{1/2}K^{1/2},\\
&KM_g\,(M_gKM_g)^{-1/2}M_gK^{1/2}
 =K^{1/2}T^{1/2}.
\end{aligned}
\tag{3}
\]

Thus the original full two-step density/source insertion has exact
kinetic form

\[
T^{1/2}
\left[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\right]
T^{1/2}.
\tag{4}
\]

Equation (3) is also the source of the inherited two-strip padding
identity [3, section 3]. Neither boundary half-power is omitted.

The fundamental link matrix acts on the complete auxiliary color index;
`M_g` acts on the full original Fock index. They commute as multiplication
operators. Applying this commutation to (3) gives

\[
\begin{aligned}
&\left[K^{1/2}M_g(M_gKM_g)^{-1/2}\right]
 U_e
 \left[(M_gKM_g)^{-1/2}M_gK^{1/2}\right]T^{1/2}\\
&\hspace{25mm}=T^{1/2}K^{-1/2}U_eK^{1/2}.
\end{aligned}
\tag{5}
\]

The adjoint gives the corresponding right boundary with
`K^(1/2) U_e^(-1) K^(-1/2)`. The same identity holds for `U_b^(-1)`.
Consequently, conjugating the complete original link-conjugated mark
gives, without an untransformed-link substitution,

\[
\begin{aligned}
T^{1/2}
\Bigl[&(K^{-1/2}U_eK^{1/2})
 (K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})
 (K^{1/2}U_e^{-1}K^{-1/2})\Bigr]T^{1/2}.
\end{aligned}
\tag{6}
\]

The subtracted un-conjugated mark is exactly (4). It cancels between
the outgoing and incoming differences in the original leading term.
Equation (6) retains both kinetic half-conjugations and the full
source between them. The charged intermediate operators act on the
complete kinematic space until the original full color contraction;
only that complete contraction is inserted in the physical trace.

## 2. Exact symmetric remainder

The inherited Haar brackets are

\[
[L_e^k,L_e^\ell]=-\epsilon_{k\ell j}L_e^j,
\qquad
[R_b^k,R_b^\ell]=\epsilon_{k\ell j}R_b^j.
\tag{7}
\]

Jacobi and the complete antisymmetric contraction give, with all
color sums understood exactly as displayed,

\[
\begin{aligned}
&\sum_{k,\ell}\epsilon_{k\ell j}
[L_e^\ell,[L_e^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]]
 =[L_e^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]],\\
&\sum_{k,\ell}\epsilon_{k\ell j}
[R_b^\ell,[R_b^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]]
 =-[R_b^j,vF_m^{\mathrm{can}}[\lambda_b^j(x)]].
\end{aligned}
\tag{8}
\]

For example the first line follows by replacing the double commutator
by one half of the commutator with `[L_e^ell,L_e^k]`; the remaining
color contraction is `sum_(k,ell) epsilon_(k ell j)
epsilon_(k ell n)=2 delta_(j n)`. The right bracket reverses its sign.

Expanding each outer anticommutator in (8) proves that the original
standalone density derivative plus its entire epsilon remainder equals

\[
\begin{aligned}
\sum_{j,k,\ell}\epsilon_{k\ell j}\Bigl(&
\{L_e^\ell,[L_e^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]\}
-\{R_b^\ell,[R_b^k,vF_m^{\mathrm{can}}[\lambda_b^j(x)]]\}\Bigr).
\end{aligned}
\tag{9}
\]

Every derivative in (8)--(9) acts on the complete coefficient,
including the spatial potential, fermion density and original coherent
source. No cubic source is cancelled merely by this rewriting. Since
the full Haar derivatives commute with `K^(1/2)`, (3) transports (9)
by replacing its complete middle coefficient with the middle factor
in (4). This argument uses factor composition, not a bare-derivative
identification across the polar unitary.

The cancellation in (8)--(9) was first found in this continuation by
`/root/electric_estimate`; the root author checked its Lie signs and
Jacobi reduction independently. That authorship is retained; it is
not counted twice as a new result.

## 3. Full electric equation on the kinetic transfer

Combining (3)--(9) with the input's exact scalar absorption [4,
equation (3)] gives the following entire equation. The source spinor
indices are explicit throughout:

\[
\begin{aligned}
&\left(\frac{I_2(\beta)}{I_1(\beta)}+\frac1\beta\right)
 T_{\chi^E_a}\\
={}&T^{1/2}\Biggl\{
\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_2\Bigl[T_j\Bigl(
(K^{-1/2}U_eK^{1/2})
(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})
(K^{1/2}U_e^{-1}K^{-1/2})\\
&\hspace{40mm}
-(K^{-1/2}U_b^{-1}K^{1/2})
(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})
(K^{1/2}U_bK^{-1/2})\Bigr)\Bigr]\\
&+\frac1{\beta^2}\sum_{x,i,j,k,\ell}
(\gamma_0\gamma_i)_{ab}\epsilon_{k\ell j}\Bigl(
\{L_e^\ell,[L_e^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\}\\
&\hspace{47mm}
-\{R_b^\ell,[R_b^k,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]\}
\Bigr)\\
&-\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\Bigl[
\left(\partial_\beta^{(e)}\log K-\partial_\beta\log\lambda_0\right)
(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})L_e^j\\
&\hspace{17mm}
+L_e^j(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})
\left(\partial_\beta^{(e)}\log K-\partial_\beta\log\lambda_0\right)\\
&\hspace{17mm}
+\left(\partial_\beta^{(b)}\log K-\partial_\beta\log\lambda_0\right)
(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})R_b^j\\
&\hspace{17mm}
+R_b^j(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2})
\left(\partial_\beta^{(b)}\log K-\partial_\beta\log\lambda_0\right)
\Bigr]\Biggr\}T^{1/2}.
\end{aligned}
\tag{10}
\]

The full positive Bessel functions and `lambda_0=2e^(-beta)I_1(beta)/beta`
have their original input definitions. No source coefficient is
differentiated by the one-bond kinetic derivative in (10).

The leading half-conjugations in (10) have exactly the orientation of
the available kinetic transport estimates. Their inserted source and
thermal placement still have to satisfy those estimates' hypotheses.
A bound proved on the complete-current column cannot simply be used
on the intervening one-gluino-density column in (10).

## 4. Both coherent orders and the physical denominator

For the original annihilator and creator coherent rows, respectively,
the complete density/source primitive in (4) is exactly

\[
K^{1/2}(v\,c^jF_m^{\mathrm{can}})K^{1/2}=c^jT,
\qquad
K^{1/2}(vF_m^{\mathrm{can}}c^{j\dagger})K^{1/2}=Tc^{j\dagger}.
\tag{11}
\]

These are the inherited canonical rows before their original spinor
dictionary is contracted. They are not a replacement of that dictionary
or the claim that a bare row equals its individual polar conjugate.
The whole marked operator, including both boundary half-powers, is
what equals the transformed physical source.

For example the exact original electric primitives become

\[
\begin{aligned}
&\frac1\beta\sum_j\{D_i^j,c^jT\}
=\frac1\beta\sum_j c^j\bigl(2D_i^jT-[D_i^j,T]\bigr),\\
&\frac1\beta\sum_j\{D_i^j,Tc^{j\dagger}\}
=\frac1\beta\sum_j\bigl(2TD_i^j+[D_i^j,T]\bigr)c^{j\dagger}.
\end{aligned}
\tag{12}
\]

Both incoming and outgoing bonds occur in D. The commutator
`[D_i^j,T]=K^(1/2)[D_i^j,vF_m^can]K^(1/2)` retains the entire
fermion tangent and all its cubic source products. Formula (12)
is the full coherent-order identity [3, equation (14)]. It does not
discard that commutator or treat T as a scalar.

With the same kinetic presentation for the complete electric-plus-
magnetic mark and every transfer, the exact physical denominator is

\[
N^3Z_Nc_2(t)
=\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2>0.
\tag{13}
\]

Its positivity and normalization are inherited; they earn no new
credit. The source in (13) remains the complete current, not (11).
Inserting any whole two-step mark in (10) between its original
thermal arcs adds its two boundary half-powers: the powers adjacent
to the one-density primitive are `(t-1)/2` and `(N-t-1)/2`.
The exact centered temporal difference and both thermal orientations
must then be applied to the entire mark, including these factors.

## 5. Domains and what has been resolved

Every complete density/source multiplication is smooth and bounded
at each finite original regulator. K and its positive fractional
powers have the original complete positive Bessel spectrum. The
Haar derivatives and kinetic scores have polynomial growth in each
representation label; their products with a positive power of K
therefore have the required bounded or Hilbert--Schmidt extensions.

The apparent inverse kinetic powers in (6) are paired. For example
its full middle expression is the closure of

\[
(K^{-1/2}U_eK)\,
vF_m^{\mathrm{can}}[\lambda_b^j(x)]\,
(KU_e^{-1}K^{-1/2}).
\tag{14}
\]

Fundamental multiplication connects only the two adjacent original
representation labels, and the exact positive Bessel recurrence bounds
each relevant eigenvalue ratio by `1+2(n+2)/beta`. That polynomial
loss times the unchanged factorial-decaying full spectrum is summable.
Both factors in (14) thus have their bounded Hilbert--Schmidt
extensions. All labels remain; this is a domain and summability
argument, not a selected representation prescription. The same
argument handles the incoming orientation, both score orders and
the finite Haar products in (10).

The new identity removes the need to differentiate the polar unitary
**for this complete factor-composition route**. It does not say that
the derivative is zero or that bare Haar derivatives are unitarily
unchanged. The separate polar derivative calculation remains relevant
when a derivative itself is conjugated outside these complete factors.

What remains is a quantitative bound for the full symmetric source and
all four score terms in (10), at the denominator (13), together with
the leading physical readout comparison and actual admissibility.
The exact placement alone proves no physical numerator sign, tuned
mass, or additional acceptance leaf.

## Immutable dependencies

All paths are under `n1/research/cliff40_20261126/15/` at the input pin.

1. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   equations (1), (2), (20): canonical source, full adjoint, kinetic presentation.
2. `b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md`,
   sections 2 and 6: original density and full polar extensions.
3. `b08_running_domain/response/polynomial_full_current_response.md`,
   section 3, equations (14)--(17): both coherent orders and exact padding.
4. `b08_current_comparison_20261128/exact_electric_scalar_absorption.md`,
   equation (3): complete electric equation, original scalar factor and source scope.
5. `b08_physical_sign_search_20261128/ward_mass/complete_color_traced_remainder.md`,
   equations (2), (4)--(10): original left/right signs and all color contractions.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.

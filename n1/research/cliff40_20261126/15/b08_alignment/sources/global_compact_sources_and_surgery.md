# Complete source atoms and same-exterior relative densities

**24 November 2026. Author: GPT-6 Astra Pro, compact agent, operated by
Li Botao. Reviewed theorem at the scope stated below.**

Separate AI scope review:
[compact_atom_independent_review.md](../extraction/compact_atom_independent_review.md).

This note uses the complete compact-support inverse and logarithm in
[`global_compact_inverse_logarithm.md`](global_compact_inverse_logarithm.md).
It gives a volume-independent relative **fermionic** density for arbitrary
same-exterior changes, with every retained and original-source degree.
It does not assert that the compact gauge integral of that density already
has a convergent connected expansion.

## 1. The exact full density

Keep the oriented fine and coarse measures of the source proof. The complete
retained Majorana spinor is `chi`; `eta` is the complete fine odd source
spinor, with left coupling `eta^T psi`. Both have all spin/color coordinates
at their respective sites. For fixed compact links, exact integration of
every fine Majorana variable gives the density relative to `d_C chi`

\[
 \begin{split}
 \rho_U(\chi,\eta)
 ={}&3^{-6V_c}\mathcal W_f(U)
       \exp\left[-\frac12\chi^TC D_{\rm out}(U)\chi\right]\\
    &\times\exp\left[\sqrt3\,\eta^TG(U)Q^\dagger\chi
                  -\frac12\eta^TG(U)C^{-1}\eta\right],\\
 &D_{\rm out}=3\mathbf1-3QGQ^\dagger .
 \end{split}                                                   \tag{1}
\]

This is the exact identity in the original
[`source_module.md`](../../stage30_20261124/wilson/fine/source_module.md),
with its actual normalization. The second source term is the complete
contact quadratic. Expanding the exponentials gives every finite exterior
coefficient; no higher degree is replaced by a mean operator.

The identity remains valid when the physical `D_W` or `D_out` is singular.
The only inverse in (1) is the uniformly accretive lifted fine inverse.
For canonical coarse measure `d chi`, the scalar denominator is instead
`Pf(3C_coarse)` as in the source proof.

## 2. Explicit row and rooted bounds for all three kernels

First use forest coordinates, retaining the 80 independent orbit Haar
variables separately. The exact average `Q` is constant here. For every
nonzero entry of `Q` or `Q^dagger`, assign the entire 81-site cell as its
connected support. Each block has norm `1/9`. Summing its 81 entries gives

\[
 \operatorname{row}(Q),\ \operatorname{row}(Q^\dagger),\
 \operatorname{root}(Q),\ \operatorname{root}(Q^\dagger)
                   \le9e^{81a}.                              \tag{2}
\]

The rooted sum uses one cell at any chosen fine root, not a volume count.
The coarser endpoint is its actual fine root position. Identity kernels
at retained roots have row and rooted norm at most `e^a`.

Use the explicit `row(G)` and `root(G)` bounds in equation (16) of the
companion proof. Product support unions then give

\[
\begin{aligned}
 \operatorname{row}(D_{\rm out})
 &\le3e^a+243e^{162a}\operatorname{row}(G),\\
 \operatorname{root}(D_{\rm out})
 &\le3e^a+243e^{162a}
                  [\operatorname{root}(G)+2\operatorname{row}(G)],\\
 \operatorname{row}(GQ^\dagger)
 &\le9e^{81a}\operatorname{row}(G),\\
 \operatorname{root}(GQ^\dagger)
 &\le9e^{81a}[\operatorname{root}(G)+\operatorname{row}(G)],\\
 \operatorname{row}(GC^{-1})&\le\operatorname{row}(G),\\
 \operatorname{root}(GC^{-1})&\le\operatorname{root}(G).
\end{aligned}                                                  \tag{3}
\]

The charge matrix acts unitarily on the existing spin block, at an
already present endpoint; it adds no new support. These bounds use full
blocks and therefore include all spinor/color/position coefficients.
They are uniform on the complete compact domain, not only on a selected
good region.

## 3. Full exterior coefficient norm and orbit sources

Give every retained generator a positive radius `h` and every canonical
fine source generator a positive radius `r`. For a finite exterior
polynomial, its norm is the sum of the absolute values of all ordered
monomial coefficients times `h` or `r` for every corresponding generator.
This norm is submultiplicative. These radii control coefficients; they
do not constrain or omit Grassmann variables.

When the full original fine source is expressed in forest coordinates,
its actual endpoint adjoint rotation remains attached to it. Every one
of the 80 nonroot orbit matrices is integrated with normalized Haar;
root frames remain fixed covariant parameters. An endpoint rotation has
compact operator norm one. Its absolute coefficient norm at radius `s`
is at most `exp(3s)`, by the three adjoint generators of norm one.
The source endpoint already belongs to the kernel support. Thus the
mixed source term acquires at most `exp(3s)` and the contact quadratic
at most `exp(6s)` in the joint compact coefficient norm. No extra root
or support cardinality is inserted by those endpoint factors.

The even logarithm of (1) is the exact sum of its scalar and quadratic
terms. Denote its rooted bound, excluding the independent constant
`-6V_c log 3`, by the following explicit expression:

\[
\begin{split}
 &\operatorname{root}(\log\rho;h,r)\ :=\
 &\quad\operatorname{root}(\log\mathcal W_f)
   +72h^2\operatorname{root}(D_{\rm out})\\
 &\qquad+144\sqrt3\,hr e^{3s}\operatorname{root}(GQ^\dagger)
   +72r^2 e^{6s}\operatorname{root}(G).
\end{split}                                                   \tag{4}
\]

Every quantity on the right has been bounded explicitly in (3) or the
companion inverse/logarithm theorem. The number 144 bounds the sum of
absolute entries of a full twelve-by-twelve block by 144 times its
operator norm; each quadratic with the factor `1/2` costs 72. Counting
coefficients before antisymmetrizing only enlarges the estimate.
The exact absolute constant in `log rho` is retained as a singleton
coarse-root scalar, with rooted bound `6e^a log 3` if needed.

Equation (4) is finite for any fixed positive radii. If a subsequent
small-interaction theorem requires a small source polynomial, one chooses
positive `h,r` using its displayed constants. This is a choice of analytic
norm, not a finite-degree truncation. The scalar Pfaffian part need not
be small and is not described as such.

An arbitrary specified source-row family is obtained by its exact linear
substitution into the canonical `eta` spinor. A uniform local norm for
that substituted family requires the family's actual row, column and
rooted support bounds. This note does not claim a uniform bound for an
unbounded source-row family merely because every individual row is finite.

## 4. Same-exterior relative density, with no coarse inverse

Let `I` be any collection of nonforest links, and let `U,U'` agree off
`I`, with identical forest orbit variables and identical coarse field.
The scalar part of `rho_(U')` is nonzero and its nonconstant part is an
exponential in a finite exterior algebra. Thus its algebraic inverse
exists even when the physical retained Dirac matrix has zero modes.
No inverse of that Dirac matrix is used. The exact ratio is

\[
\begin{split}
 \rho_U\rho_{U'}^{-1}
 ={}&\frac{\mathcal W_f(U)}{\mathcal W_f(U')}
 \exp\Bigl[-\frac12\chi^TC
                     (D_{\rm out}(U)-D_{\rm out}(U'))\chi\\
 &\quad+\sqrt3\,\eta^T(G(U)-G(U'))Q^\dagger\chi
       -\frac12\eta^T(G(U)-G(U'))C^{-1}\eta\Bigr].
\end{split}                                                   \tag{5}
\]

Every atom whose compact support misses the changed links cancels
identically in the logarithm of (5). Assign a surviving atom to a tail
of a changed link and sum its two values. Equations (3)–(4) give

\[
 \boxed{
 \|\log\rho_U-\log\rho_{U'}\|_{h,r}
 \le2|I|\operatorname{root}(\log\rho;h,r),\qquad
 \|\rho_U\rho_{U'}^{-1}\|_{h,r}
 \le\exp[2|I|\operatorname{root}(\log\rho;h,r)].}
                                                               \tag{6}
\]

The norm in (6) includes every retained and canonical fine-source
coefficient at every lattice site. Its bound costs the changed set,
not the complete lattice volume and not the total number of distant
sources. Original orbit-source coefficient factors are already paid
in (4). For fixed real orbit variables their costs improve to one.

For two disjoint changed sets, form the alternating difference on the
same four configurations as in the companion proof. Every surviving
support contains both changes, while all source endpoints remain in it.
Connected support cardinality and its exponential weight yield

\[
 \boxed{
 \|\Delta_I\Delta_J\log\rho\|_{h,r}
 \le4\min\{|I|,|J|\}\operatorname{root}(\log\rho;h,r)
       e^{-a(\operatorname{dist}(I,J)+1)}.}                    \tag{7}
\]

Equations (6)–(7) are deterministic same-exterior estimates valid even
on completely rough exteriors. The reference factor in (5) still
depends on that common exterior and is not replaced by a constant.
This is exactly the distinction needed before attempting a normalized
gauge contour integration.

## 5. A precise integrated use, and the remaining gauge inequality

For any probability law on the full compact variables, and any measurable
event on `I`, the coefficient norm of the expectation of the relative
fermionic factor in (5), with that event, is at most

\[
 \exp[2|I|\operatorname{root}(\log\rho;h,r)]
                         \ \mathbb P(\text{that event}).       \tag{8}
\]

This follows by summing absolute coefficients under the integral and
using (6). It remains valid conditionally and after integrating the
actual exterior marginal. All scalar factors, including the fine
Pfaffian ratio, are present in (5); there is no unexplained replacement
of the law by a different Pfaffian weight.

When the chosen law already contains `W_f`, a sharper version factors
that scalar ratio out of (5) and applies (8) only to its complete
Grassmann exponential. Then the scalar part of (4) is omitted from
the bound, while its occurrence in the actual probability law is kept.
This avoids charging the fine Pfaffian twice.

The current compact marginal tail theorems can therefore pay all
canonical source degrees with a cost exponential only in the changed
set. This statement does **not** turn their dependent bad-set events
into independent polymer activities. Taking a logarithm after the
remaining compact integration generates cumulants of those events
and of their exterior-dependent reference factors.

The first missing C12 inequality is still a connected, normalized
mixed GOOD/rough activity estimate after integrating its collars,
with the same retained/source family and summable spatial and scale
losses. The same-exterior cancellations proved here remove the
fermion determinant/source locality obstacle in that inequality;
they do not prove its gauge-field or multiscale part.

## 6. Physical normalization

The positive scalar `W_f` belongs to the fine lifted block. Integration
over the complete retained `chi` supplies its full coarse Pfaffian,
and source insertions supply the corresponding complete bordered
Pfaffians. The scalar integral with `W_f` alone is not the physical
source-free gauge marginal. No step in this note divides by a vanishing
physical zero-mode coefficient or substitutes a mean Dirac operator for
the full polynomial (1).

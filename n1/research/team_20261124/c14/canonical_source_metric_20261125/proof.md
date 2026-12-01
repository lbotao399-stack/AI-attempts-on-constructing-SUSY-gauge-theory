# Exact canonical source metric and its physical-resolution scope

Human operator: Li Botao. Derivation: OpenAI ChatGPT, delegated agent
`milestone_route_audit`. Independent review is requested separately. This note
retains the original Wilson gauge law, one full adjoint Majorana field, all
spinor/color positions and all coincident source coefficients.

Task: bounded C14 source-mechanism investigation. Canonical input:
`a573a6a4aab8412655530317e6e4fae2dac7e617`. Issue #14 is open and was unassigned
when read during this work. Suggested bounded repository scope:
`n1/research/team_20261124/c14/canonical_source_metric_20261125/`.
No remote modification or milestone closure is made by this draft.

**Prior result and precise new content.** The physical spatial-square/time-absolute
smearing theorem, its complete subset source bound, and the four C14 scope
interfaces were already proved in
[`physical_resolution_transfer_bound.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md).
Its full-row constant is `sqrt(18145)/9` on the common mass interval. The new
results here are the exact source Gram matrix (4), the improved constants (7)
and (8), and the physical scalar composite operator-norm obstruction (14).
Section 3 reapplies the existing physical-smearing argument with these improved
constants; it does not enlarge that theorem's source class.

## 1. Exact inherited definitions

Use the complete thermal transfer and source map of
[`source_transfer_theorem.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md),
equations (1), (3), (8), (9), (11)–(15), (23), (24).
Its symbols `B`, `A`, `P`, `M`, `S`, `F_kappa`, `c` keep precisely their
source meanings. There are `q=6V_s` canonical annihilation operators in `c`.
The vector of linear canonical operators has annihilation entries first,
creation entries second. In particular

\[
P=\frac{A}{2\kappa},\qquad M=2\kappa B^{-1},\qquad
S=\begin{pmatrix}I&P^\dagger\\0&I\end{pmatrix}
  \begin{pmatrix}M^{-1}&0\\0&M^T\end{pmatrix}
  \begin{pmatrix}I&0\\P&I\end{pmatrix}.
\tag{1}
\]

The positive matrix `S` represents conjugation by `F_kappa` on that full
linear-operator space. Functional calculus gives `S^{1/2}` and `S^{-1/2}`
for the corresponding half conjugations. No mode restriction is used.

The original Wilson normalization is

\[
\lambda=\sqrt{2\kappa}\,\chi,
\qquad \kappa=\frac1{2(m+4)},\qquad m>-1.
\tag{2}
\]

It is equation (3) of
[`current_and_ward.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8dacbdc8b7edef99362347318f66de3fa810fbcd/n1/research/stage30_20261124/wilson/ward/current_and_ward.md).
The coherent coordinates of the full spinor are `psi=v`, `bar(psi)=u^T epsilon`
for `chi=(u,v)^T`; their change of row coordinates is unitary and preserves
the Euclidean norm on the complete spinor/color row. The charge matrix and
the exact relation `chi^T C chi/2 = bar(psi) psi` are fixed in equations (2)–(5) of
[`all_slab_majorana_transfer.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md).

## 2. The full source Gram matrix is exact

Invert (1) in the indicated order. No commutation of `P` and `M` is assumed:

\[
S^{-1}=
\begin{pmatrix}
M&-MP^\dagger\\
-PM&(M^T)^{-1}+PMP^\dagger
\end{pmatrix},
\qquad
S=
\begin{pmatrix}
M^{-1}+P^\dagger M^TP&P^\dagger M^T\\
M^TP&M^T
\end{pmatrix}.
\tag{3}
\]

For the original field `lambda`, the factor `sqrt(2 kappa)` in (2)
cancels the linear factor `(2 kappa)^{-1/2}` in the exact source map.
Thus its coherent annihilation part is represented by
`F_kappa^{-1/2} c F_kappa^{1/2}`, and its creation part by
`F_kappa^{1/2} c^dagger F_kappa^{-1/2}`. These are adjoints of one another.

The annihilation coefficient rows are the first `q` rows of `S^{-1/2}`;
the creation coefficient rows are the last `q` rows of `S^{1/2}`.
Their diagonal Gram blocks are the first diagonal block of `S^{-1}` and
the last diagonal block of `S`. Their mixed Gram blocks are zero, because
`S^{-1/2} S^{1/2}=I` and the row sets are disjoint. Consequently the full
coherent source coefficient Gram matrix is exactly

\[
\begin{pmatrix}M&0\\0&M^T\end{pmatrix}.
\tag{4}
\]

Equivalently, the transformed annihilators obey the exact anticommutation
identity

\[
\left\{F_\kappa^{-1/2}c_iF_\kappa^{1/2},
F_\kappa^{1/2}c_j^\dagger F_\kappa^{-1/2}\right\}
=M_{ij}I,
\tag{5}
\]

and the anticommutators between two transformed annihilators vanish.
The latter follows directly from conjugating the original annihilator
anticommutator. All `q` positions remain.

The actual spatial shifts give

\[
M^{-1}=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),
\qquad
(m+1)I\le M^{-1}\le(m+7)I.
\tag{6}
\]

The bound is valid on every compact link configuration. For any complete
original linear row `h`, the canonical anticommutation relation and (4) give

\[
\boxed{\displaystyle
\|\widehat{h\lambda}\|
\le\frac{\|h\|_2}{\sqrt{m+1}}.}
\tag{7}
\]

The row can depend measurably on the spatial links on the same slice;
replace its norm by the essential supremum in that case. Bounded continuous
rows are sufficient for the inherited source algebra. At `m=0`, the
constant in (7) is exactly one. On the entire common interval
`|m|<=1/2592` it is at most `sqrt(2592/2591)`. Negative bare masses in this
interval therefore cause no loss in this particular same-measure estimate.

## 3. Coincident polynomials and physical spacetime smearing

At one time, a product of original linear insertions must still be mapped
as a whole. For a product of `r` full rows, expand each row into its coherent
annihilation and creation parts, move the annihilation factors before the
creation factors with the exact Grassmann signs, and apply equation (8)
of the inherited source theorem to each term. Equations (4)–(7) bound every
such term. The triangle inequality and the Euclidean two-term inequality
give the explicit bound

\[
\left\|\widehat{(h_1\lambda)\cdots(h_r\lambda)}\right\|
\le\left(\frac{2}{m+1}\right)^{r/2}
\prod_{s=1}^r\|h_s\|_2.
\tag{8}
\]

No coincident contact is dropped: the entire reordered polynomial is mapped.
For a single row use the stronger (7). Equation (8) is not asserted sharp.

Suppose each insertion at a fixed slice is gauge invariant and its coefficients
depend only on that slice's spatial links. Then it preserves the physical
Hilbert space. The exact thermal trace identity and Schatten inequality of
the source theorem yield the product of its operator norm bounds, with the
**original physical partition function in the denominator**. This includes
odd gauge-invariant insertions and both signs of the individual many-time
background Pfaffians. No absolute-to-signed partition comparison is invoked.

For cubic spacing `a`, let `f(t,x;U_t)` be a full row coefficient whose gauge
contraction with `lambda(t,x)` is gauge invariant and whose gauge dependence
uses only spatial links on slice `t`. Its physically smeared field is

\[
a^4\sum_{t,x}f(t,x;U_t)\lambda_{\rm phys}(t,x)
=\sum_t\sum_x a^{5/2}f(t,x;U_t)\lambda(t,x),
\qquad \lambda_{\rm phys}=a^{-3/2}\lambda.
\tag{9}
\]

The exact row norm on one time slice is

\[
\left(\sum_x\|a^{5/2}f(t,x;U_t)\|^2\right)^{1/2}
=a\left(a^3\sum_x\|f(t,x;U_t)\|^2\right)^{1/2}.
\tag{10}
\]

Summing its time-slice bounds gives

\[
\boxed{\displaystyle
\frac{a}{\sqrt{m+1}}
\sum_t\sup_{U_t}
\left(a^3\sum_x\|f(t,x;U_t)\|^2\right)^{1/2}.}
\tag{11}
\]

For a fixed finite ordered list of such spacetime sources, expand the time
sums and group equal-time insertions before using the exact source map.
The absolute thermal coefficient is bounded by the product of the quantities
(11), multiplied by `2^{r/2}` for `r` total rows. Each distinct-time singleton
can retain the stronger factor one. The sum of the absolute time-smearing
weights justifies all finite sums without an additional temporal-volume factor.
Thus bounded discrete spatial-square/time-absolute test norms give a
cutoff-independent bound even for negative bare mass in the common interval.

At equal time, the spatial smear uses row `a^{3/2}f(x)` and has exact row norm
`(a^3 sum_x ||f(x)||^2)^{1/2}`. This is precisely the cancellation of the
`a^{-3/2}` field normalization by spatial square summation.

These are uniform bounds, not convergence or nontriviality statements. They
hold for any trajectory staying in a compact subinterval of `m>-1`, without
asserting the existence or location of the interacting critical trajectory.

## 4. A full physical scalar composite defeats a uniform operator-norm extension

Use the complete gauge-invariant scalar insertion over one spatial torus:

\[
a^3\sum_x\frac12\lambda_{\rm phys}(x)^TC\lambda_{\rm phys}(x)
=\sum_x\frac12\lambda(x)^TC\lambda(x)
=2\kappa\sum_{i=1}^{q}\bar\psi_i\psi_i.
\tag{12}
\]

The source order is important. The coherent formula gives

\[
\widehat{2\kappa\sum_i\bar\psi_i\psi_i}
=-\sum_{i=1}^q
 (F_\kappa^{-1/2}c_iF_\kappa^{1/2})
 (F_\kappa^{1/2}c_i^\dagger F_\kappa^{-1/2}).
\tag{13}
\]

The negative of (13) is positive. The exact anticommutation matrix (5)
shows it is at most `(Tr M)I`. It attains that eigenvalue on the normalized
vector proportional to `F_kappa^{-1/2}|0>`: all its transformed annihilators
annihilate this vector. Hence the fiber operator norm is **exactly** `Tr M`.

This also gives an actual physical-space statement. The section
`F_kappa(U)^{-1/2}|0>` is continuous and gauge covariant because the vacuum
is invariant and the density transforms covariantly. Its normalized section
therefore lies in the physical Hilbert space. Multiplying it by gauge-invariant
scalar wave functions localizes where the continuous gauge-invariant function
`Tr M(U)` is largest. Thus the physical multiplication-operator norm equals
the maximum of `Tr M(U)` over all spatial link configurations. By (6),

\[
\boxed{\displaystyle
\frac{6V_s}{m+7}
\le
\left\|\widehat{a^3\sum_x\lambda_{\rm phys}(x)^TC
                                  \lambda_{\rm phys}(x)/2}\right\|_{
\rm physical}
\le\frac{6V_s}{m+1}.}
\tag{14}
\]

At fixed spatial side `R` with `V_s=(R/a)^3`, the lower bound is
`6R^3/[(m+7)a^3]`. All six coherent modes per site, equivalently every
original Majorana spinor and adjoint color, are included. This is not a
colored insertion or a removed-mode calculation.

The obstruction concerns a uniform **operator-norm** bound for the bare
coincident composite. It does not rule out renormalized distributional
or energy-domain estimates. Such estimates require additional input beyond
the bounded canonical field argument. A simple vacuum contact subtraction
does not turn the full composite into a uniformly bounded operator on all
states; its occupation operator has the same spectral width `Tr M`.

More generally, any gauge-invariant scalar identity counterterm leaves the
fiber spectral diameter `Tr M` unchanged. Its shifted operator norm is at
least `Tr M/2`, by the triangle inequality applied to the two endpoints.
Both endpoint sections are physical: besides the empty transformed vacuum
above, the section proportional to `F_kappa^{1/2}|filled>` is annihilated by
every transformed creator. The completely filled Fock state is gauge
invariant because every local adjoint gauge determinant is one. Consequently
even an arbitrary gauge-dependent scalar identity subtraction leaves the
physical operator norm at least `3V_s/(m+7)`. This strengthens the obstruction
without excluding energy-domain or distributional renormalization.

## 5. Precise remaining C14 interfaces

1. **Slice locality.** Equations (7) and (11) use spatial gauge coefficients
   on the insertion's own slice. The actual repeated coarse row contains
   transports through many times. The known hierarchical trace-majorant
   obstruction is `16/(81a^2 R)`, not a defect repaired by the new sharper
   constant. Arbitrary bounded functions of the whole gauge history do not
   automatically admit a bounded sum of slice-local physical operator words.
2. **Charged intermediate sectors.** A root-colored Wilson-line-dressed
   gluino need not preserve the physical Hilbert space. A globally invariant
   pair may propagate an adjoint static sector between its two times. The
   same-space Schatten cancellation then does not apply. A bound for the
   corresponding static-to-physical trace ratio is an additional theorem.
   The existing static-screening obstruction rules out simple gauge-frame
   form comparisons in either direction, even on a finite lattice.
3. **The requested source norm.** The retained contact norm takes absolute
   coefficients, normalizes at a prescribed terminal gauge field, and takes
   a separate terminal supremum. A bound on a gauge-integrated physical
   thermal word is not that conditional norm or an absolute gauge integral.
   The retained pin also need not be a product of slice-local physical
   insertions. Positivity of the unconditioned physical transfer alone does
   not prove a uniform conditional denominator bound.
4. **Composites and curvature.** Fine curvature rows carry their physical
   `a^{-2}` and coupling factors. The spatial row bound need not stay finite
   after those factors. Equation (14) already exhibits a full scalar
   coincident composite whose uniform operator norm diverges. The complete
   renormalized composite/source family remains to be controlled.

Relevant exact sources:
[hierarchical majorant obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage35_20261124/sources/hierarchical_majorant_obstruction.md),
[static-sector obstruction](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e27bc520247e9b16d5e4d74d503b0c3f41e6364c/n1/research/october_ym_majorana_20261124/wilson/signed_window/static_screening.md),
[actual retained contact norm](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/270710e6ce458e376997b17bdf79bb1b84af8bbe/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_contact_norm.md).

The result is an exact improvement to the constants in the existing
same-measure physical source theorem and a precise composite obstruction.
It does not enlarge the proved source class, close C14 or change any
milestone score.

## 6. Finite replay

`verify_transfer_car.py` checks the source block inverse and, independently,
the full two-mode Fock conjugations with a nonzero pair field. It uses
`M=diag(1/2,2)` and `P_(12)=3/2`. The positive density's square root has
vacuum/two-particle block `[[17/10,3/5],[3/5,4/5]]`. The transformed
anticommutator is exactly `diag(1/2,2)`, the full mixed-row Gram is
`diag(1/2,2,1/2,2)`, and the scalar norm spectrum is exactly
`{0,1/2,2,5/2}`. This is a finite auxiliary algebra replay; it does not
replace the complete Wilson proof in sections 1–5 or its domain statements.

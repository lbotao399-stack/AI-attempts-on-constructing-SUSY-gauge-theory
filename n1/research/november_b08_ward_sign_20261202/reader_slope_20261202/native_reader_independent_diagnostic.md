# Native reader signs and the complete finite thermal diagnostic

2 December 2026. Task `cliff40-16`, Issue 150, original Wilson–Majorana
B08.3.3; scientific input PR292 at
`36a8350b928c93aa84a1be1c319dff7405d2d341`. Human operator: 李博滔.
Author of this separate diagnostic and its checker: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/null_reader_review`. The principal physical
slope theorem and the repaired four-reader proof have different
authors. This is an exact finite diagnostic, not an evaluation of the
interacting Wilson gauge law or a counterexample to its reader signs.

## 1. The three strictness statements are different

The original slope and reader weight are

\[
G_+=-\partial_0^c c_2,\qquad
G_+I+(\partial_0^c c_1)\gamma_0.
\]

Complete Majorana adjunction pairs both ordered transfer orientations.
It makes the ordinary reader symmetric around the thermal midpoint,
and the `gamma_0` reader antisymmetric. It does not force the two
centered derivatives to have comparable magnitude. In particular,
strict `G_+`, a strict original Wronskian, and a strictly positive
four-reader current Gram do not imply that the displayed spin weight
is positive semidefinite.

The checker below proves that these three strict properties coexist
with either sign of the smallest spin-weight eigenvalue in complete
finite native Majorana fixtures. It also checks the exact filled-state
frame correction needed by the earlier four-reader proof. No original
physical state or source is replaced by these fixtures in an analytic
claim about the gauge theory.

## 2. Whole native source, partition and thermal arcs

Use the original native diagonal temporal Clifford matrix, all six
canonical modes, all 64 Fock states and all four output rows. The
balanced Majorana row retains both its creator and annihilator orders.
All three colour directions and all three spatial Clifford planes have
nonzero real coefficients in the checker. Their complete magnetic CAR
square is exactly `17/49` times the identity on the full Fock space.

The finite transfer is the exterior-power operator
`T=Gamma((1/4)I_6)`. Its complete ordinary partition is

\[
Z_N=(1+4^{-N})^6.
\tag{1}
\]

This is compatible with the full finite Gaussian number matrix
`B_m=4I_6` at `m=-1/2`, with scalar spatial Wilson coefficient
`(7/2)I_6`. These are finite matrices, not an assertion that this number
matrix is the original gauge-dependent Wilson matrix on the lattice.
The canonical Gaussian density has the additional scalar `4^6`.
The checker retains that scalar in the normalization identity: its
`N` transfer powers cancel only against the same complete partition.

The finite electric column uses the complete matrices `i gamma_0 gamma_i`
on the same native Majorana row. The explicit scalar `i` is a skew
coefficient ensuring the original coherent adjunction. It is not
identified with the original Haar derivative. For the full finite
current `v_1 chi^E+chi^B`, use the inherited real coefficient
`0<v_1<=1`. Both columns are nonzero. The complete source marks are
literally `T widehat(chi) T`, with the primitive column between its two
transfer factors. Their squared trace has original arc exponents
`t-2` and `N-t-2`; combining the complete marked padding gives primitive
exponents `t` and `N-t`. All 4096 ordered state pairs occur in each trace.

The exact integrated readings at every integer `0<t<N` are

\[
\begin{aligned}
c_2(t)&=\frac{17(1+v_1^2)}{49N^3}
 \frac{4^{-t}+4^{-(N-t)}}{1+4^{-N}},\\
c_1(t)&=\frac{17(1-v_1^2)}{49N^3}
 \frac{4^{-t}-4^{-(N-t)}}{1+4^{-N}}.
\end{aligned}
\tag{2}
\]

Both images and the ordinary partition remain in (2). The original
centered difference consequently gives

\[
\begin{aligned}
G_+&=\frac{255(1+v_1^2)}{392N^3}
 \frac{4^{-t}-4^{-(N-t)}}{1+4^{-N}},\\
\partial_0^c c_1&=-\frac{255(1-v_1^2)}{392N^3}
 \frac{4^{-t}+4^{-(N-t)}}{1+4^{-N}}.
\end{aligned}
\tag{3}
\]

Their complete Wronskian, with its two independent reader products, is

\[
\boxed{
c_1\partial_0^c c_1-c_2\partial_0^c c_2
=\frac{15v_1^2}{2}\left(\frac{17}{49N^3}\right)^2
 \frac{4^{-2t}-4^{-2(N-t)}}{(1+4^{-N})^2}>0
\quad(0<t<N/2).}
\tag{4}
\]

The smallest eigenvalue of the actual reader weight is instead

\[
\boxed{
G_+-|\partial_0^c c_1|
=\frac{255}{196N^3}
 \frac{v_1^2 4^{-t}-4^{-(N-t)}}{1+4^{-N}}.}
\tag{5}
\]

At the prescribed separation, its precise positivity threshold is

\[
t=N/3:\qquad
G_+\ge|\partial_0^c c_1|
\quad\Longleftrightarrow\quad v_1^2\ge4^{-N/3}.
\tag{6}
\]

For `v_1=1` and `v_1=1/2`, the weight is strictly positive at every
admitted period. For `v_1=4^(-N)`, it has one positive and one negative
native eigenvalue, each with its full two-spin multiplicity. In all
three families `G_+>0`, (4) is strict, and the full four-reader Gram
is strictly positive. Its four leading principal minors are checked
without discarding any spin output or thermal orientation.

There is no general algebraic inconsistency in the positive-weight
premise, and it does not follow from the other strictness properties.
Its sign in the actual interacting Wilson theory remains a separate
problem. The original pole argument used by the accompanying analytic
extension establishes physical strictness; it does not supply the
orientation comparison in (6) for the physical source.

## 3. The exact native filled-state correction

The native row-adjoint matrix is `-C gamma_0` and anticommutes with
`gamma_0`. On the fully occupied state, the entire adjoint electric
test occupies the negative native temporal rows, and the entire
adjoint magnetic test the positive rows. Therefore their respective
inner products with their `gamma_0` transforms equal minus and plus
their own squared norms. They are nonzero, rather than orthogonal.

The full unitary change
`2^(-1/2)[[I,-I],[I,I]]` transforms both the Clifford matrices and the
complete source. The checker verifies all ordered norm and temporal
readout entries under this simultaneous change. Retaining a native
filled-state column while transforming only `gamma_0` is not a valid
basis change.

For the existing four coefficients, the first complete filled-state
test depends on `(v_1-v_3,v_2+v_4)`. Complete coherent adjunction sends
the coefficient vector to
`(conjugate(v_1),conjugate(v_2),-conjugate(v_3),-conjugate(v_4))`,
with the same full Hilbert–Schmidt norm. Its test controls the
complementary pair. The exact coefficient identity is

\[
|v_1-v_3|^2+|v_1+v_3|^2
+|v_2+v_4|^2+|v_2-v_4|^2
=2\sum_{j=1}^4|v_j|^2.
\tag{7}
\]

The principal correction note proves how both complete Cauchy steps
scale with these pairs. Averaging the two valid lower bounds restores
the original quantitative four-reader constant. The checker here
independently verifies (7), the actual native filled vectors and the
full-adjoint norm equality for six complex coefficient choices,
including cases where one pair vanishes.

## 4. Executed verification and scope

The separately written checker imports no author verifier. It evaluates
the full native finite model at `N=36,39,42,60` and each of the three
nonzero electric coefficients above. It also checks a complete
commuting positive transfer for which the source norm is positive but
`G_+=0`; current coercivity alone does not exclude that case.

```sh
python3 -I -B verify_native_reader_independently.py \
  --source-cache /path/to/source-cache \
  --output native_reader_independent_receipt.json
```

The final execution passes **369 exact assertions**. Its receipt binds
the verifier and the four immutable source files in
`native_reader_independent_sources.json`. Superseded developmental
replays are not additional evidence counts. The complete fixtures
verify their finite identities. They do not evaluate the unrestricted
physical gauge integral, change the acceptance criterion, award points,
or supply Lean verification.

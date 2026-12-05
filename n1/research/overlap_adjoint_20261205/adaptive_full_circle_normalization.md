# Exact overlap-circle normalization on all adaptive rows

Issue #305; task `overlap-adjoint-20261205`; adjoint overlap C14/C15.
Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro,
`/root/source_integrability`, internal AI research contribution.
Input main: `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.

Use the complete matrices and row maps `D`, `A`, `F`, `S`, `P_0`,
`R_0`, `Q_b`, `Q_B`, the widths `b<B`, and the original charge forms
from [the exact adaptive terminal representation](adaptive_original_terminal_ratio.md).
In particular

\[
A=D+F^*F,\qquad S=1-FA^{-1}F^*,\qquad
\operatorname{Re}S=S^*(1+FF^*)S,
\qquad R_0F=\sqrt{t_b}\,Q_B,
\]

where `t_b=2/(b-1)`, `R_0R_0^*=1`, and `Q_BQ_B^*=1`.
All original and additional adaptive rows remain in the matrices below.
The only change of Grassmann coordinates is an invertible transformation
on that entire row space.

## 1. The complete normalized matrix satisfies the original circle

The [adaptive lift](adaptive_physical_block_lift.md) gives

\[
0\le F^*F\le(t_b+1/7)1\le(8/7)1,
\qquad
1\le1+FF^*\le(15/7)1.
\tag{1}
\]

The square root of `1+FF^*` is its positive Hermitian square root.
Multiplication of the exact identity for `S` on both sides by this
square root proves

\[
\begin{aligned}
&\operatorname{Re}\big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big]\\
&\quad=
\big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big]^*
\big[(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\big].
\end{aligned}
\tag{2}
\]

Consequently `1-2(1+FF^*)^{1/2}S(1+FF^*)^{1/2}` has adjoint times
itself equal to the identity. It is a square finite matrix, hence is
unitary. Multiplying in the opposite order proves normality of the
matrix in (2). Its spectrum lies on the same circle as the original
`D`; in particular its operator norm is at most one.

The original chirality, charge-transpose identity and antiunitary reality
also hold for the complete matrix in (2). Indeed `F` is real and spin
trivial, `S^*=chir S chir`, and `1+FF^*` commutes with chirality and
intertwines the original charge forms. Positive square roots preserve
these identities. Thus (2) gives the original Ginsparg--Wilson identity,
with the same factor two, on all adaptive rows.

No zero mode is removed. The following maps are mutually inverse between
the original kernel and the kernel of the matrix in (2):

\[
v\longmapsto(1+FF^*)^{-1/2}Fv,
\qquad
z\longmapsto A^{-1}F^*(1+FF^*)^{1/2}z.
\tag{3}
\]

This follows from `SFv=0` for `Dv=0` and from the kernel bijection in
the adaptive terminal proof. Both maps commute with chirality. The two
chiral nullities, not merely their difference, are unchanged.
For every original zero mode the explicit norm bounds are

\[
\frac{1}{60b^2}\|v\|^2
\le\|(1+FF^*)^{-1/2}Fv\|^2
\le\frac8{15}\|v\|^2.
\tag{4}
\]

For the lower bound use `(1+FF^*)^{-1}\ge(7/15)1` and the established
`\|Fv\|^2\ge\|v\|^2/(28b^2)`. For the upper bound use

\[
F^*(1+FF^*)^{-1}F=F^*F(1+F^*F)^{-1}\le(8/15)1.
\]

## 2. The physical terminal mean remains coisometric

The complete transformed row map obeys the exact identity

\[
\begin{aligned}
&\big[(1+t_b)^{-1/2}R_0(1+FF^*)^{1/2}\big]
 \big[(1+t_b)^{-1/2}R_0(1+FF^*)^{1/2}\big]^*\\
&\qquad=(1+t_b)^{-1}
  \big[R_0R_0^*+(R_0F)(R_0F)^*\big]=1.
\end{aligned}
\tag{5}
\]

It is real, spin trivial, charge compatible and gauge covariant. Its
support stays in the original terminal cells: the matrix `1+FF^*` is
block diagonal over the original intermediate `b`-cells, and `R_0`
uses only the intermediate cells belonging to each original `B`-cell.
All original thermal transports are retained.

Apply the invertible change `z\mapsto(1+FF^*)^{1/2}z` to the full
Grassmann integral (2) of the adaptive terminal proof, reusing its bound
integration variable `z`. The Berezin Jacobian is
`det(1+FF^*)^{-1/2}`. With `h=B/b` and
`c_h=(B-b)/(2B)`, the complete original polynomial becomes exactly

\[
\begin{aligned}
&\frac{P_0c_h^{r/2}}
 {\operatorname{Pf}(C_y)\det(1+FF^*)^{1/2}}
\int dz\,\exp\Bigg[
\frac12z^TC_z(1+FF^*)^{1/2}S(1+FF^*)^{1/2}z\\
&\quad+\frac1{2c_h}
\left(\chi_B-
\sqrt{\frac{b+1}{2B}}\,
(1+t_b)^{-1/2}R_0(1+FF^*)^{1/2}z\right)^T C\\
&\hspace{42mm}\cdot
\left(\chi_B-
\sqrt{\frac{b+1}{2B}}\,
(1+t_b)^{-1/2}R_0(1+FF^*)^{1/2}z\right)
\Bigg].
\end{aligned}
\tag{6}
\]

The scalar identity used here is

\[
\frac{c_b}{h}(1+t_b)
=\frac{b-1}{2B}\frac{b+1}{b-1}
=\frac{b+1}{2B}.
\]

In particular (6) retains every ordered terminal coefficient and every
original contact, also when the fine vacuum vanishes. The auxiliary
orientation `Pf(C_y)` is not replaced by its modulus.

The insertion strength for the coisometric row in (5) is exactly

\[
\frac{(b+1)/(2B)}{c_h}=\frac{b+1}{B-b}.
\]

Therefore the positive source polynomial of
[the terminal quadratic response](terminal_quadratic_response.md)
has parameter and scalar contact

\[
\boxed{
x=\frac{b+1}{B+1},\qquad
c_h\left(1+\frac{b+1}{B-b}\right)=\frac{B+1}{2B}.
}
\tag{7}
\]

On invertible fields the right-hand scalar is precisely the Hermitian
part of the original terminal inverse Dirac matrix. The change of row
coordinates does not replace `B` by an independently chosen physical scale.

The skew covariance is also unchanged. On an invertible original field,
the matrix inversion identity gives

\[
\begin{aligned}
&(1+FF^*)^{-1/2}S^{-1}(1+FF^*)^{-1/2}-1\\
&\quad=(1+FF^*)^{-1/2}
 F(D^{-1}-1)F^*(1+FF^*)^{-1/2}.
\end{aligned}
\]

Sandwiching this expression by the row in (5) and its adjoint gives
`[2/(b+1)]Q_B(D^{-1}-1)Q_B^*`. Multiplication by the parameter in (7)
therefore recovers exactly `[2/(B+1)]Q_B(D^{-1}-1)Q_B^*`.
No improvement of an unbounded inverse moment follows from this coordinate
change. Equations (6) and (8) remain the valid formulas at singular fields.

Integrating all terminal variables in (6) gives the original fine
vacuum. Since `Pf(C_z)=Pf(C_y)` on the stated even thermal family,
its pointwise expression is

\[
\boxed{
p_0=
\frac{P_0}{\det(1+FF^*)^{1/2}}
\frac{\operatorname{Pf}\!\left(
 C_z(1+FF^*)^{1/2}S(1+FF^*)^{1/2}\right)}
 {\operatorname{Pf}(C_z)}.
}
\tag{8}
\]

The normalized Pfaffian in (8) is nonnegative with the original
orientation; this also follows directly from the original vacuum
identity. Thus all same-field scalar factors and zero sectors survive
the normalization.

## 3. The new scalar correction is explicit on each adaptive partition

Fix one of the original intermediate `b`-cells. If it is not split,
its contribution to `det(1+FF^*)` is exactly `(1+t_b)^12`.

If it is split, let `A` run over its final nested cells, with their
existing side lengths `a`. These cells partition the `b`-cell, so
`\sum_A a^4=b^4`. Exact composition of the original transported means
gives `Q_bQ_A^*` equal to `(a/b)^2` times the original root transport.
This follows by grouping the normalized root-to-site sum by final cell;
the nested physical path factors at that final cell's root. The root
transport is unitary on its complete spin and adjoint-color space.

The row metric on this cell has original-row diagonal `(1+t_b)1`,
additional-row diagonals `(1+1/(7a^2))1`, and original-to-additional
blocks equal to `\sqrt{t_b}\,a/(\sqrt7 b^2)` times those transports.
The additional cells have disjoint support, hence no mixed blocks
between distinct additional rows. Its ordinary Schur determinant is
therefore exactly

\[
\boxed{
\left[
 \prod_{A\ {
 \rm final\ in\ the\ split\ cell}}
       \left(1+\frac1{7a^2}\right)
 \left(1+t_b-
       \frac{t_b}{b^4}\sum_{A\ {
       \rm final\ in\ the\ split\ cell}}
       \frac{a^4}{7a^2+1}\right)
\right]^{12}.
}
\tag{9}
\]

The exponent twelve counts all four spin and three adjoint-color
coordinates. Each transport times its adjoint cancels inside the
Schur complement. The remaining bracket satisfies the sharper bounds

\[
1+\frac78t_b
\le
1+t_b-\frac{t_b}{b^4}\sum_A\frac{a^4}{7a^2+1}
\le1+t_b,
\tag{10}
\]

because `a\ge1` and `\sum_Aa^4=b^4`.

The full scalar correction in (8) is the product of the inverse sixth
powers of the scalar factors in (9), and `(1+t_b)^{-6}` for each
unsplit cell. It depends on the adaptive cell sizes alone. On every
open set with a fixed adaptive partition, every gauge derivative of
this correction is zero. Across partition changes the correction can
jump; (6) and (8), not a claim of global differentiability, preserve
the original integral there.

## 4. A locality bound for the complete normalized matrix

Group all retained rows by their original intermediate `b`-cell.
For two different such cells at fine graph distance `d`, the block
of the matrix in (2) has operator norm at most

\[
\boxed{
\frac{960}{7}\,b^2
\exp\!\left[-\frac{2^{-22}d}{b^2}\right].
}
\tag{11}
\]

Indeed the off-diagonal block of `S` is `-FA^{-1}F^*` on those
two cells. Each restricted row map has norm at most `\sqrt{8/7}`,
each metric square root has norm at most `\sqrt{15/7}`, and the
adaptive fine inverse has block norm at most
`56b^2 exp[-2^{-22}d/b^2]`. Their product is
`56(8/7)(15/7)b^2=(960/7)b^2` times that exponential.
The diagonal and global operator norms are at most one by (2).

## Scope and verification

This proves an exact full-row overlap-circle representation, its physical
source parameter, complete Berezin normalization, chiral-kernel preservation,
locality estimate and explicit partition scalar. The normalized residual
matrix need not be the overlap of a new Wilson stencil. Its row geometry
and dimension are field dependent. No next-input membership or uniform
bound for the original gauge-integrated source/vacuum ratio is inferred.
C14 and C15 remain open under their unchanged acceptance criteria.

Finite replay:
`python3 -I -B n1/research/overlap_adjoint_20261205/check_adaptive_full_circle.py`.
The finite matrices retain four spin and three adjoint-color coordinates
per cell and test both nonsingular and detected-singular inputs. They
are algebra fixtures, not evaluations of the physical gauge integral.
The one-terminal-cell fixtures have `Pf(C_terminal)=-1`, unlike the
even physical lattice. Their checker explicitly retains the corresponding
normalized Gaussian-kernel sign and the auxiliary `Pf(C_y)`, and verifies
that integrating the signed terminal polynomial recovers the original
fine vacuum. The physical proof above uses its original even-cell ordering.

Signed: ChatGPT GPT-6 Astra Pro, `/root/source_integrability`.

# Exact thermal flat-holonomy zero modes and a nonzero full-source coefficient

Human operator: Li Botao. Author: GPT-6 Astra Pro,
`/root/overlap_verifier`, 5 December 2026 (Asia/Shanghai).
Input main: `496b64b7c802cf87e13431a8b22630ea45a352a2`.
This is an exact finite-background calculation for the new overlap route.
It neither changes the Wilson route nor proves an integrated infrared bound.

The normalization, matrices, source ordering and orientation are exactly those
of [measure_and_chiral.md](measure_and_chiral.md):
`overlap=(1+chir polarity(H))/2`, `D_m=m+(1-m)overlap`,
`C=spinJ^{-1}chir`, and every Berezin coefficient is divided by the same
constant `Pf(C)`. The donor spin matrices are those in
[Cliff.lean](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Cliff.lean),
and the Wilson kernel is the one in
[Gap.lean](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Operator/Gap.lean).
For the stipulated even temporal extent, `Pf(C)=(-1)^|Lambda|=1` in the
stated coordinate ordering. Every displayed denominator `Pf(C)` is therefore
literally one; it records the orientation and introduces no new factor.
There is no change of field normalization. In the calculation below `k` counts
the spatial momenta equal to pi, `spinJ` is the donor's four-by-four spin
matrix, and the Pauli matrices have their usual two-by-two entries.

## 1. An admitted full gauge field with thermal zero modes

Take two sites in each of four directions. Directions 1, 2 and 3 are periodic;
direction 4 is antiperiodic. At all sites set

\[
 U_1=U_2=U_3=1_2,
 \qquad U_4=\frac{1_2+i\sigma_3}{\sqrt2}.
\]

Every elementary plaquette is exactly `1_2`. Therefore this field obeys every
positive fundamental plaquette cap, in particular the packet's `1/120` cap.
The temporal holonomy and its adjoint are

\[
 U_4^2=i\sigma_3,
 \qquad \operatorname{Ad}(U_4^2)
       =\operatorname{diag}(-1,-1,1).
\]

The antiperiodic seam multiplies this by `-1`. The combined temporal
holonomy is therefore `+1` on adjoint colors 1 and 2 and `-1` on color 3.
This does not change the imposed spin structure; it is the holonomy of an
allowed gauge field in that spin structure.

Explicitly,

\[
 \operatorname{Ad}(U_4)=
 \begin{pmatrix}0&1&0\\-1&0&0\\0&0&1\end{pmatrix}.
\]

On the first two colors the complete two-time-site translation is

\[
 T_4=
 \begin{pmatrix}0&0&0&1\\0&0&-1&0\\0&-1&0&0\\1&0&0&0\end{pmatrix},
 \qquad T_4^2=1_4.
\]

It has eigenvalues `+1` and `-1`, each twice. On color 3 the same
antiperiodic translation has eigenvalues `+i` and `-i`, once each.
All translations commute for this field.

## 2. The complete 192-mode spectrum

For the eight spatial momentum choices, let `k` be the number of spatial
translation eigenvalues equal to `-1`. Its multiplicity is
`binomial(3,k)`. The donor kernel is

\[
 H_0=-1+\sum_{\mu=1}^4
 \left(1-\frac{T_\mu+T_\mu^\dagger}{2}
 +\gamma_\mu\frac{T_\mu-T_\mu^\dagger}{2}\right),
 \qquad H=\texttt{chir}\,H_0.
\]

For charged colors 1 and 2, the spatial difference terms and temporal
difference term all vanish. At temporal eigenvalue `+1`,

\[
 H_0=-1+2k,
 \qquad
 \texttt{overlap}
 =\frac12\left(1+\frac{-1+2k}{|-1+2k|}\right)
 =\begin{cases}0,&k=0,\\1,&k=1,2,3.\end{cases}
\]

At temporal eigenvalue `-1`,

\[
 H_0=1+2k,
 \qquad \texttt{overlap}=1.
\]

Both temporal eigenvalues have two color-time eigenvectors and each has
four spin components. Thus the charged part contains exactly

\[
 2\cdot4=8\text{ zero modes},\qquad
 8\cdot2\cdot2\cdot4-8=120\text{ modes with overlap eigenvalue }1.
\]

For neutral color 3, temporal eigenvalue `+i` or `-i` gives

\[
 H_0=2k\pm i\gamma_4,\qquad
 H^2=H_0^\dagger H_0=(4k^2+1)1_4,
\]

\[
 \texttt{overlap}
 =\frac12\left(1+
 \frac{2k\pm i\gamma_4}{\sqrt{4k^2+1}}\right).
\]

Since `gamma_4` has eigenvalues `+1` and `-1`, each twice, each spatial
momentum contributes the two eigenvalues

\[
 \frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right)
 \; +\;\frac{i}{2\sqrt{4k^2+1}},
 \qquad
 \frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right)
 \; -\;\frac{i}{2\sqrt{4k^2+1}},
\]

each four times. The neutral part has `8*8=64` modes. The total is

\[
 8+120+64=192=16\cdot4\cdot3.
\]

The zero modes have four positive and four negative chiralities, so this
particular background has index zero. It is not a nonzero-index example.
The Hermitian Wilson kernel has no zero modes: its smallest absolute
eigenvalue is exactly one. Thus the overlap operator is defined and local
while its physical massless fermion operator has a kernel.

## 3. Exact oriented Pfaffian for every mass in the packet's interval

For a neutral eigenvalue, direct multiplication of the conjugate pair gives

\[
\begin{aligned}
&\left|m+(1-m)\left[
 \frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right)
 +\frac{i}{2\sqrt{4k^2+1}}\right]\right|^2\\
&=m^2+2m(1-m)\frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right)
 +(1-m)^2\frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right)\\
&=m^2+(1-m^2)\frac12\left(1+\frac{2k}{\sqrt{4k^2+1}}\right).
\end{aligned}
\]

Every conjugate pair appears four times per spatial momentum. Therefore

\[
 \det D_m=m^8\prod_{k=0}^3
 \left[m^2+(1-m^2)\frac12
 \left(1+\frac{2k}{\sqrt{4k^2+1}}\right)\right]^{4\binom3k}.
\]

The Pfaffian is defined by the complete antisymmetric matrix `C D_m` and
the fixed Berezin orientation, not by this determinant. Its square has
the displayed value. The finite-algebra positivity theorem in
[measure_and_chiral.md](measure_and_chiral.md), together with
`Pf(C D_1)/Pf(C)=1`, fixes its sign and gives the exact identity

\[
 \boxed{\frac{\operatorname{Pf}(C D_m)}{\operatorname{Pf}(C)}
 =m^4\prod_{k=0}^3
 \left[m^2+(1-m^2)\frac12
 \left(1+\frac{2k}{\sqrt{4k^2+1}}\right)\right]^{2\binom3k}.}
\]

It holds for `0<m<=1`; polynomial continuity includes `m=0`. In particular,
the complete massless vacuum coefficient is zero. No zero mode has been
removed from that coefficient.

## 4. Eight explicit physical sources retain a nonzero coefficient

For each donor spin component `s=1,2,3,4` and adjoint color `a=1,2`, define
a source vector on all 16 sites by

\[
 v_{s,a}(x_1,x_2,x_3,0)=\frac14 e_s\otimes e_a,
 \qquad
 v_{s,a}(x_1,x_2,x_3,1)
 =-\frac14e_s\otimes\operatorname{Ad}(U_4)e_a.
\]

These are the packet's ordinary source smearings in the existing lattice
normalization. The factor `1/4` makes their finite-dimensional norms one:
each vector has 16 site contributions of squared norm `1/16`.
They are real and orthonormal, spatially constant, and satisfy

\[
 T_4v_{s,a}=v_{s,a},\qquad
 \texttt{overlap}\,v_{s,a}=0.
\]

Order them as
`(1,1),(1,2),(2,1),(2,2),(3,1),(3,2),(4,1),(4,2)` and place them as the
eight columns of `V`. This is only a list of eight linear sources; the
fermion integral still contains all 192 original coordinates.
Their charge-form matrix is

\[
 V^T C V=(\texttt{spinJ}^{-1}\texttt{chir})\otimes1_2,
 \qquad \operatorname{Pf}(V^T C V)=1.
\]

To compute the coefficient, complete these orthonormal vectors to a real
orthogonal basis of determinant one. This is a full change of integration
variables, not a deletion or a separate theory for the nonzero modes.
The quadratic form has the exact block `m V^T C V` on the first eight
variables and zero cross blocks, because `D_m V=mV` and
`D_m^T C=C D_m`. Inserting all eight ordered linear source forms
`(v_{s,a}^T lambda)` saturates that entire block. Its vacuum integral
is `m^4 Pf(V^T C V)=m^4`, whereas its saturated integral is one.
Consequently the full inserted coefficient is exactly

\[
\begin{aligned}
&\frac{1}{\operatorname{Pf}(C)}
 \int d\lambda\;
 \prod_{s=1}^{4}\prod_{a=1}^{2}(v_{s,a}^T\lambda)
 \exp\!\left(\frac12\lambda^T C D_m\lambda\right)\\
&=\prod_{k=0}^3
 \left[m^2+(1-m^2)\frac12
 \left(1+\frac{2k}{\sqrt{4k^2+1}}\right)\right]^{2\binom3k}.
\end{aligned}
\]

At zero mass this equals the strictly positive exact number

\[
 \boxed{\frac14
 \left(\frac{\sqrt5+2}{2\sqrt5}\right)^6
 \left(\frac{\sqrt{17}+4}{2\sqrt{17}}\right)^6
 \left(\frac{\sqrt{37}+6}{2\sqrt{37}}\right)^2>0.}
\]

Equivalently it is the complete 200-by-200 bordered Pfaffian

\[
 \frac1{\operatorname{Pf}(C)}
 \operatorname{Pf}\begin{pmatrix}
 C\,\texttt{overlap}&V\\-V^T&0_8
 \end{pmatrix}.
\]

The insertion sign in this formula is `(-1)^(8*7/2)=1`. This calculation
does not divide by the zero massless background Pfaffian. At positive
mass, the inserted-to-vacuum ratio on this particular background is
exactly `m^{-4}`. Thus a pointwise massive inverse bound cannot be
continued uniformly to `m=0`, even on flat admitted thermal fields.
The joint gauge-integrated massless normalization and its full source
coefficients remain defined by the undivided polynomial.

## 5. Independent finite verification and scope

Run

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/verify_overlap.py \
  --output n1/research/overlap_adjoint_20261205/verification_receipt.json
```

The program constructs all 192 spin-color-site modes and directly eliminates
the full skew matrix to compute each Pfaffian. It compares those values to
the exact mass polynomial and directly evaluates the 200-by-200 bordered
Pfaffian. The symbolic checks include the explicit temporal zero-mode
matrix and the eight-source orientation. Floating residuals and thresholds
are recorded as numerical diagnostics, separately from the algebra above.

The same neutral factor cubed is the complete free thermal Pfaffian on the
2^4 lattice with every link equal to the identity; the program checks that
formula as an additional control. A nonflat rational admitted field and a
large local gauge transformation test the complete gauge-covariant
construction. A separate four-mode algebraic example tests the invalid
inference from even index to divisibility by four; it is explicitly not
identified with an actual topological lattice field.

No bound uniform in physical resolution, spatial volume, gauge integration
or the number of renormalization steps follows from this finite example.
It proves an actual admitted zero-mode/source phenomenon and prevents its
accidental loss in a future transfer argument.

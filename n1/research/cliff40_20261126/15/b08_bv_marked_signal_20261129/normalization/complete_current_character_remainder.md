# Original one-link character remainder at the actual complete-current norm

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Input: PR #232, `836b6f54e8a21c5478d0f681924a3e88bb29420b`.

This is an actual-current consequence of the inherited logarithmic
kinetic estimate. It bounds replacement of one original kinetic factor
by its prescribed character kernel at one specified current cut. The
same argument gives an extensive bound for replacement of the entire
spatial kinetic product. That bound supplies no strict complete-current
margin on the original running family. No signed numerator, determinant
margin, or tuned mass is established.

## 1. Unchanged source and the inherited physical moment

Retain

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta=4\log N,\qquad
J=\lceil16\beta\rceil-2.
\tag{1}
\]

Use precisely the kinetic-centered presentation of
[the logarithmic volume theorem](inputs/complete_current_logarithmic_volume_cancellation.md),
equations (1)--(3). The original transfer and every complete marked
source are transformed by its one common polar unitary. Thus

\[
T=K^{1/2}vF_m^{\rm can}K^{1/2},\qquad
\sum_a\left\|
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2=N^3Z_Nc_2(t)>0.
\tag{2}
\]

The norm is the complete physical Hilbert--Schmidt norm. The sum
contracts all four original output spinor positions. Both complete
thermal arcs, all sites and occupations, both electric half-clovers,
the complete density derivative, and the magnetic part remain inside
the unchanged marked source in (2).

The one-link convolution on link `e` is the original `K_e`. Its
eigenvalue on every matrix element of the complete highest-weight
representation `n` is

\[
\lambda_n=\frac{2e^{-\beta}}{\beta}I_{n+1}(\beta),\qquad
I_l(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{2k+l}}{k!(k+l)!}.
\tag{3}
\]

`K_{e,J}` denotes the one-link character convolution already fixed
by [the complete marked comparison](inputs/complete_marked_current_comparison.md),
equations (2), (4), (5): its eigenvalue is exactly `lambda_n` for
`0 <= n <= J`, and zero otherwise. It changes only this original
kernel; no physical source, field domain, spinor space, or Pfaffian
polynomial is replaced. Let `K_J` mean the product of these same
one-link kernels over all `3N^3` original spatial links.

Equations (12)--(13) of the logarithmic volume theorem and equation
(19) of
[the complete normalization theorem](inputs/actual_current_logarithmic_normalization.md)
give the actual normalized complete kinetic moment

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[-\log\frac K{\lambda_0^{3N^3}}\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{35mm}\le
2^{45}N^3[1+\log(1+\beta)].
\end{aligned}
\tag{4}
\]

The exact spatial translation and cubic symmetry of this complete
current make each of its `3N^3` one-link logarithmic moments equal.
The commuting one-link logarithms add to the logarithm in (4).
Consequently, at this same cut,

\[
\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\hspace{35mm}\le\frac{2^{45}}3[1+\log(1+\beta)].
\end{aligned}
\tag{5}
\]

These are imported actual-model estimates, not assumptions about the
unknown electric mixed response. A different inserted source need
not have the same symmetry or the same normalized moment.

## 2. An exact logarithmic gap at the prescribed character boundary

The following bound holds for every real `beta >= 4` and every integer
`l >= ceil(16 beta)-1`:

\[
\boxed{\frac{I_l(\beta)}{I_1(\beta)}<e^{-31\beta}.}
\tag{6}
\]

In particular it applies to both Bessel orders at the two boundary
representations `n=J` and `n=J+1`, and to every higher representation.
No cutoff is enlarged.

Here is the complete estimate. Termwise positivity in (3) gives

\[
I_l(\beta)\le
\frac{(\beta/2)^l}{l!}
\exp\!\left(\frac{\beta^2}{4(l+1)}\right),\qquad
I_1(\beta)>\frac\beta2.
\tag{7}
\]

Indeed, `(l+k)! >= l! (l+1)^k` for every nonnegative integer `k`.
Also

\[
\log l!\ge\int_1^l\log x\,dx
=l\log l-l+1,
\qquad e<3,
\qquad l!>(l/3)^l.
\tag{8}
\]

The domain gives

\[
l\ge16\beta-1\ge\frac{63}4\beta,
\qquad\frac{3\beta}{2l}\le\frac2{21},
\qquad e^2<9<\frac{21}2.
\tag{9}
\]

Combining every factor, including `2/beta <= 1/2`, yields

\[
\begin{aligned}
\frac{I_l(\beta)}{I_1(\beta)}
&<\frac2\beta\left(\frac{3\beta}{2l}\right)^l
\exp\!\left(\frac{\beta^2}{4(l+1)}\right)\\
&<\frac12\exp\!\left[-2l+\frac{\beta^2}{4(l+1)}\right]\\
&\le\frac12\exp\!\left[-\left(\frac{63}2-\frac1{63}\right)\beta\right]
=\frac12e^{-3967\beta/126}
<e^{-31\beta}.
\end{aligned}
\tag{10}
\]

Thus every highest-weight label `n >= J` has

\[
-\log(\lambda_n/\lambda_0)>31\beta.
\tag{11}
\]

The lower boundary `n=J` is included in (11) for the separate
electric-boundary calculation. The one-link kernel remainder below
begins at `n=J+1`.

## 3. One original kinetic factor at the actual current cut

The commuting functional calculus of the original one-link kernels
now gives the complete quadratic-form inequality

\[
\boxed{
K_e^{-1/2}(K_e^{1/2}-K_{e,J}^{1/2})^2K_e^{-1/2}
\preceq\frac{-\log(K_e/\lambda_0)}{31\beta}.}
\tag{12}
\]

To check (12), use all labels in (3). For `n <= J`, its left
coefficient is zero. For `n > J`, its left coefficient is one and
(11) bounds the right coefficient strictly above one. Every magnetic
matrix label in each representation is retained. The relative kernel
difference in (12) has a bounded extension of norm at most one from
the complete polynomial domain.

There is no unrestricted inverse transfer in this argument. The
actual current column in (2) lies in the range of `K_e^{1/2}`: its
left exponent is at least one, so its outermost transfer is exactly
`K^{1/2}vF_m^{can}K^{1/2}`. The bounded extension is the result of
replacing that one outer half-kinetic factor by its prescribed
character factor, with the remaining entire column untouched.

Combining (5) and (12) proves the new actual-source bound

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
(K_e^{1/2}-K_{e,J}^{1/2})K_e^{-1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le\min\!\left\{1,
\frac{2^{45}}{93\beta}[1+\log(1+\beta)]\right\}.
\end{aligned}}
\tag{13}
\]

The divisor is the actual full-current norm in (2). On the prescribed
family the second entry in (13) is exactly

\[
\frac{2^{43}}{93}
\frac{1+\log(1+4\log N)}{\log N}\longrightarrow0,
\tag{14}
\]

uniformly over the original signed mass window. This is a local
kinetic-kernel comparison at the stated full-current cut. It is not
the finite-character current center, because the other kinetic
factors, spatial density, and complete marked source in (13) remain
those of the original physical transfer.

## 4. The exact spatial-product loss

The same complete coefficient calculation applies to the product
over all `3N^3` links. If at least one label exceeds `J`, the total
logarithmic energy exceeds `31 beta`. Hence

\[
K^{-1/2}(K^{1/2}-K_J^{1/2})^2K^{-1/2}
\preceq\frac{-\log(K/\lambda_0^{3N^3})}{31\beta}.
\tag{15}
\]

Using (4), with exactly the same original source and divisor, gives

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
(K^{1/2}-K_J^{1/2})K^{-1/2}
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad\le\min\!\left\{1,
\frac{2^{45}N^3}{31\beta}[1+\log(1+\beta)]\right\}.
\end{aligned}}
\tag{16}
\]

On the original family the second entry is greater than one at
every admitted period. In fact `log N < N` gives the exact lower
bound on that *upper-budget expression*

\[
\frac{2^{45}N^3}{31\beta}[1+\log(1+\beta)]
>\frac{2^{45}N^2}{124}>1.
\tag{17}
\]

Therefore (16) supplies only the bound one on that family. Equation
(17) is not a lower bound for the actual remainder. It shows precisely
why the available first logarithmic moment, despite (13), cannot
certify a strict whole-product margin. Replacement of every temporal
factor and the spatial density is not performed by (16).

## 5. Boundary of the physical conclusion

The complete original electric mark additionally requires both
character boundary kernels and both endpoint orderings, with the
entire fermion density and source between them. The logarithmic
moment in (5) is for the complete current column at one specified
cut. It is not a bound for an intermediate column containing only
an electric canonical row, nor for a column obtained by moving a
boundary kernel through that density. No such ordering or source
comparison is asserted here.

The prescribed character center still needs its actual lower margin
against the complete source-weighted remainder. The original signed
numerator needs two actual signs with determinant exclusion on its
possible-zero set, or the original regular sequence with
`N |P / widehat delta| -> 0`. No such values or sequence are obtained.
The original Pfaffian polynomials, singular strata, Ward contacts,
both independent histories in numerator products, and actual `c2`
normalization are unchanged.

The companion verifier has one primary mathematical method group:
the exact character-gap arithmetic and its complete coefficient
comparison. It checks finite explicit full-label instances and all
rational constants; the all-period estimates are proved above.
The three immutable source checks and reviewer replays are separate
provenance checks, with no additional primary count.

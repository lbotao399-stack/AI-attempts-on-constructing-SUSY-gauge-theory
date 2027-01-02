# Two heights for the original vacuum and conditional comparisons

OpenAI Codex, 2027-01-01. C14. Compare the baseline
[vacuum estimate](../../research/overlap_adjoint_20261205/overlap_folded_vacuum_dec24.md)
and [compression](../../research/overlap_adjoint_20261205/overlap_thermal_probe_log_dec24.md).
The following argument uses the same scalar for the log loss,
the entropy and the near-zero count. It avoids a mass change
at an intermediate exponential and an eigenvalue counting
hypothesis for the original interacting ensemble.

## 1. Returning to the physical integral

Use [heat](heat.md) and [floor](floor.md) with their conventions.
Let $s=2^{-\lfloor(19/25)\log_2\alpha\rfloor}$,
$\omega=2^{-\lfloor(7/16)\log_2\alpha\rfloor}$ and
$e^{-B\alpha}\le m\le e^{-b_0\alpha}$ for fixed $B>b_0>0$.
Write $\mathbb P_m$ for the actual positive measure with
single Majorana factor, and $t=m/\sqrt{1-m^2}$. Put
\[
 L_y=\log\int e^{F_y}\,d\mu,\qquad
 \mathfrak e_s=C\ell^C\alpha^{-3-3\epsilon},\qquad
 \mathfrak e_\omega=C\ell^C\alpha^{-7/4}.
\]
For $y=s,\omega$ we have
\[
  -CVm^2/y^2\le L_y-\log Z_m\le V\mathfrak e_y .                    \tag{1}
\]
For the lower bound use the scalar upper inequality in floor §3,
$\log p_m\le F_y+24Vm^2/y^2$. For the upper bound, on
$\mathcal G_{2K}$ the upper difference
$F_y-\log C_0(1/(8r))$ costs at most
$CV\ell(y^4+r^{-4})$ by the last calculation of floor §3.
Use floor (3) and the second line of heat (1) at coefficient
one. For $s$, the power $76/25$ exceeds $3+3\epsilon$.
For $\omega$ it is the fourth power of the height that dominates.
This proof also gives (1) for all smaller nonnegative masses,
including zero by continuity, and uses no small eigenvalue
information outside the event.

For $v=e^{-b_0\alpha/2}$ the same scalar inequality gives
\[
 0\le\log(Z_v/Z_m)\le V\mathfrak e_s+24Vv^2/s^2,\qquad
 D_{\rm KL}(\mathbb P_m\Vert\mathbb P_{\rm g})
                 \le CV\ell^C\alpha^{-199/100}.                     \tag{2}
\]
The first bound uses monotonicity and (1). For the second apply
Jensen in the physical probability to its density relative to
the pure measure. With $Z_{\rm g}=\int d\mu$, the upper bound
is $\log\mathbb E_{\rm g}p_m^2-2\log(Z_m/Z_{\rm g})$.
Use the scalar inequality twice and (1) to bound it by
\[
 \log\mathbb E_{\rm g} e^{2W_s}
        -2\log\mathbb E_{\rm g} e^{W_s}
            +48Vm^2/s^2+2V\mathfrak e_s.
\]
The first line of heat (1) cancels its extensive term. The
same proof applies at zero mass, where zero-density fields
have zero entropy contribution.

At $0\le m\le e^{-b_0\alpha}$, $0<z\le2e^{-b_0\alpha}$ we obtain
\[
 \boxed{\quad V^{-1}\mathbb E_m\operatorname{Tr}
       \frac{z^2}{A^2+z^2}\le C\ell^C\alpha^{-4-3\epsilon} .\quad}   \tag{3}
\]
Indeed each singular value $x$ of $D$ through
$e^{-3b_0\alpha/4}$ contributes at least $b_0\alpha/16$ to
$\log(p_v/p_m)$ at large $\alpha$, since its mass-$m$
value is at most $\sqrt2 e^{-3b_0\alpha/4}$, its mass-$v$
value at least $v$, and the Pfaffian has half the logarithmic
weight. Every other contribution is nonnegative. The expectation
of this log is at most $\log(Z_v/Z_m)$ by Jensen on $p_m>0$,
including the massless case with an inequality in the normalization.
The remaining multipliers in (3) cost at most
$4e^{-b_0\alpha/2}$ apiece on $32V$ slots. This proves (3).
The estimate at zero concerns a bounded trace in vacuum units
and cannot replace the undivided saturated coefficients.

## 2. A direct comparison for a compressed logarithm

For $m>0$ in the stated exponential interval and $u>0$ set
\[
 f(u)=(\omega^2/(u+\omega^2))^3,\qquad
 \Phi(u)=-\log(1-f(u)).
\]
For the compression $M=I(A^2+t^2)I$ to any fixed set $I$
of sites, including the 32 slots per site,
\[
 \mathbb E_m\operatorname{Tr} f(M)
 \le \mathbb E_m\operatorname{Tr}\Phi(M)
 \le C |I|\ell^C\alpha^{-7/4}.                                      \tag{4}
\]
Here $|I|$ denotes site count. Use the quarter logarithm in
\[
 p_m=(1-m^2)^{8V}\det(A^2+t^2)^{1/4}.
\]
In the scalar $F_\omega$ replace $A^2$ everywhere by $A^2+t^2$
and call the result $\widetilde F$. Its increase is at most
$24Vt^2/\omega^2$, by differentiating the three terms.
For $u=x^2+t^2$ and $z=\omega^2/(u+\omega^2)$ the per-slot
difference satisfies
\[
 4\left(\widetilde F_{\rm slot}-\tfrac14\log u\right)
   =-\log(1-z)-z-z^2/2
   =\sum_{n\ge3}\frac{z^n}n\ge \Phi(u)/3 .
\]
Only the multiples of three have been used. Therefore
\[
 \mathbb E_m\operatorname{Tr}\Phi(A^2+t^2)
 \le 12\mathbb E_m(\widetilde F-\log p_m)
 \le 12(L_\omega-\log Z_m+24Vt^2/\omega^2)
\]
by Jensen in the same probability and $1-m^2\le1$.
For the compression apply scalar Jensen in each extended
eigenvector. Indeed $f$ is convex positive with $f<1$, and
$-\log(1-z)$ convex increasing. This gives
$\operatorname{Tr}\Phi(M)\le\operatorname{Tr}I\Phi(A^2+t^2)I$
before averaging. Translation with restored AP signs and
(1) give (4). No truncation at $u=0$ has been used on the
positive mass range.

## 3. A rank budget for conjugated inverses

For every real 1-Lipschitz site weight $\varphi$ let
$S=e^{c\omega\varphi}$ with $c$ sufficiently small.
For any $h\ge1$, each of $M^{-1}$ and $(SMS^{-1})^{-1}$
is a sum of a matrix of rank at most
$9\operatorname{Tr}\Phi(M)/h$ and one of norm at most
$14\omega^{-2} e^h$. To check this let $Q=M+\omega^2$.
By finite §2 both row and column sums of the difference of
the conjugated full $A$ from $A$ are at most $Cc\omega$.
Using $\|A I Q^{-1/2}\|\le1$ and $\|Q^{-1/2}\|\le1/\omega$
in the two linear terms and quadratic term gives
\[
 \|Q^{-1/2}(SMS^{-1}-M)Q^{-1/2}\|\le C(c+c^2)\le1/2 .
\]
Thus $R=(SMS^{-1}+\omega^2)^{-1}$ is $Q^{-1/2}LQ^{-1/2}$
with $\|L\|\le2$. It has norm at most $2/\omega^2$ and
Schatten three norm at most $2\|Q^{-1}\|_3$. For
$G=1-\omega^6 R^3$ the negative log determinant equals
$\operatorname{Tr}\Phi(M)$ by similarity. The sum of positive
log singular values of $G$ costs at most
$\|\omega^6 R^3\|_1\le8\operatorname{Tr} f(M)$ using trace
norm and $\sigma_j(1-B)\le1+\sigma_j(B)$. Hence the stated
rank suffices for the singular values below $e^{-h}$.
Use $(SMS^{-1})^{-1}=G^{-1}(R+\omega^2R^2+\omega^4 R^3)$
and split the inverse of $G$. The same argument with $\varphi=0$
gives the other bound. This avoids paying the possibly large
condition number of the diagonal conjugation.

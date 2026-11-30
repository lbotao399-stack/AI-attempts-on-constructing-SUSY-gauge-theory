# Exact endpoint comparison and the complete coherent principal source

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #234, 241518db6c7078a89101b7c955c6997ca5dba7c6,
tree 05b46f992853aaa063f029d7cc6b3f994bc1ae9e.

This calculation tests comparison through the original electric
derivative. It determines the sharp endpoint constant, retaining the
opposite original left/right Lie signs and every other finite kinetic
factor. It then constructs physical tests at every spatial momentum
for the coherently summed principal source. Their exact nonvanishing
ratio survives the full original fermionic source map. This does not
decide the complete ordered thermal boundary/current ratio.

The coordinating author /root suggested testing complete two-link
angular-momentum addition. The author found that the original Lie
signs and other finite link factors change that test, derived the
all-label optimum, and constructed the coherent physical witnesses.
Distinct review is recorded separately.

## 1. Original signs, residual and domains

Keep the original family
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,\quad
\beta_N=4\log N,\quad J=\lceil16\beta_N\rceil-2.
\tag{1}
\]
The proof holds for every \(\beta\ge4\) with
\(J+2=\lceil16\beta\rceil\), hence throughout (1).

The original endpoint is
\(D_i^j=L^j_{(x,i)}+R^j_{(x-e_i,i)}\).
[The complete temporal-clover calculation](inputs/complete_temporal_clover_commutator.md),
equation (19), fixes
\[
[L^j,L^k]=-\sum_l\epsilon_{jkl}L^l,\qquad
[R^j,R^k]=\sum_l\epsilon_{jkl}R^l,\qquad [L^j,R^k]=0.
\tag{2}
\]
The last relation holds on the two different endpoint links, and for
the original left/right actions on one link. Both sets are Haar-skew
adjoint. Their signs are not changed to make the two brackets agree.

Use the complete original convolution and its finite character
counterpart. The inherited endpoint residual is
\[
\frac1\beta K^{-1/2}
\left[D_i^jK_J-\beta\left(D_i^j\sum_e x_e\right)K_J\right]
K^{-1/2}.
\tag{3}
\]
The bracket is an integral kernel before composition; its derivative
acts on the first kernel argument. Its one-link boundary is exactly
\[
-e^{-\beta}\left[
I_{J+1}(\beta)X^j\operatorname{tr}_{(J+1)/2}
+I_{J+2}(\beta)X^j\operatorname{tr}_{J/2}\right].
\tag{4}
\]
The full label \(n\) has eigenvalue
\(2e^{-\beta}I_{n+1}(\beta)/\beta\).
These are the coefficients in
[the inherited two-boundary theorem](inputs/actual_current_two_boundary_bound.md).
Expression (3) first acts on the full finite gauge-polynomial domain,
with every fermion coefficient allowed. Its bounded extension is the
inherited one. No inverse of \(K_J\) or of a thermal transfer occurs.

## 2. Every finite factor and the correct angular-momentum addition

Let \(n,l\) denote the integer representation labels on the outgoing
and incoming links. If any other link has label above \(J\), (3) is
zero on that complete joint label. Otherwise its coefficients
multiplying the original \(L^j,R^j\) are exactly:

| Endpoint labels | Coefficient of \(L^j\) | Coefficient of \(R^j\) |
|---|---|---|
| \(n=l=J\) | \(-I_{J+2}/[2(J+1)I_{J+1}]\) | \(-I_{J+2}/[2(J+1)I_{J+1}]\) |
| \(n=J,\ 0\le l<J\) | \(-I_{J+2}/[2(J+1)I_{J+1}]\) | \(0\) |
| \(l=J,\ 0\le n<J\) | \(0\) | \(-I_{J+2}/[2(J+1)I_{J+1}]\) |
| \(n=J+1,\ 0\le l\le J\) | \(-I_{J+1}/[2(J+2)I_{J+2}]\) | \(0\) |
| \(l=J+1,\ 0\le n\le J\) | \(0\) | \(-I_{J+1}/[2(J+2)I_{J+2}]\) |
| Every other pair | \(0\) | \(0\) |

All Bessel arguments are \(\beta\). In particular, at \((J+1,J)\)
the incoming term is zero because its unaffected outgoing finite
factor has label \(J+1\). Omitting that other finite factor would
give a different operator.

By (2), \(-iL\) and \(+iR\) are commuting standard Hermitian angular
momenta. The original \(-\sum_j(D_i^j)^2\) is the square of their
**difference**. If \(s\) is the spin of their sum, its complete range is
\[
s=|n-l|/2,\ |n-l|/2+1,\ldots,(n+l)/2.
\]
On each entire coupled representation,
\[
\boxed{
-\sum_j(D_i^j)^2
=\frac{n(n+2)+l(l+2)}2-s(s+1).
}
\tag{5}
\]
Its minimum, attained at \(s=(n+l)/2\), is
\[
\frac{(n-l)^2+2n+2l}{4}.
\tag{6}
\]
At \((n,l)=(J+1,J)\) this is \(J+3/4\). The value \(3/4\)
would apply to adding two same-sign Hermitian angular momenta,
which does not represent the original \(L+R\).

## 3. Sharp endpoint bound and the original derivative scale

For every original input \(\Psi\) in the endpoint form domain,
\[
\boxed{\begin{aligned}
&\sum_j\left\|
\frac1\beta K^{-1/2}
[D_i^jK_J-\beta(D_i^j\sum_e x_e)K_J]K^{-1/2}\Psi
\right\|^2\\
&\qquad\le
\frac{(J+1)(J+3)}{4(J+2)^2(4J+3)}
\left[\frac{I_{J+1}(\beta)}{I_{J+2}(\beta)}\right]^2
\sum_j\|D_i^j\Psi\|^2.
\end{aligned}}
\tag{7}
\]
Here \(\Psi\) is an arbitrary original gauge/Fock input, not a new
source. All labels occur in (7); colored outputs have their full
kinematic norm on physical inputs.

For the \(J+1\) row, the denominator (6) for \(l\le J\) is
\(J+3/4+(J-l)^2/4\). It is smallest at \(l=J\).
The exact Casimir of its only surviving derivative is
\((J+1)(J+3)/4\), giving (7).
For the \(J\) row with the other label below \(J\), the largest ratio is
\[
\frac{J(J+2)}{4(J+1)^2(4J-1)}
\left[\frac{I_{J+2}(\beta)}{I_{J+1}(\beta)}\right]^2.
\tag{8}
\]
Its denominator is minimized at \(l=J-1\), because (6) is then
\(J-1/4+(J-1-l)^2/4\).
When both labels are \(J\), the whole residual is a scalar multiple
of \(D_i^j\); its ratio is at most (8), since
\(J(J+2)-(4J-1)=(J-1)^2\ge0\).
Every other row is zero. This exhausts the complete label list.

The positive Bessel recurrence gives
\[
\frac{2(J+2)}\beta
<\frac{I_{J+1}(\beta)}{I_{J+2}(\beta)}
<1+\frac{2(J+2)}\beta\le\frac{67}{2}.
\tag{9}
\]
Consequently the coefficient in (7) satisfies the exact bounds
\[
\boxed{
\frac4\beta
<
\frac{(J+1)(J+3)}{4(J+2)^2(4J+3)}
\left[\frac{I_{J+1}(\beta)}{I_{J+2}(\beta)}\right]^2
<
\frac9{2\beta}.
}
\tag{10}
\]
For the lower inequality, its lower expression from (9), minus
\(4/\beta\), has numerator
\[
(J+2)(J+2-16\beta)+20\beta-1>0.
\]
For the upper inequality use
\(4J+3\ge64\beta-5\ge251\beta/4\) and
\(4489/1004<9/2\).
Expression (8) is below
\(1/[4(4J-1)]<1/(4\beta)\), so it cannot exceed (7).

Equality in (7) is attained at labels \((J+1,J)\) and coupled spin
\(s=J+1/2\). It also has a full physical polynomial witness.
Take five edge-disjoint paths from a site to its direction-1 neighbor:
the direct link; the other \(N-1\) links of that periodic coordinate
line; and the three-link detours through \(+e_2,-e_2,+e_3\).
Give these paths labels \(J+1,J,J,J,1\), respectively.
At both endpoints, couple the first two spins to \(J+1/2\), the last
three to \(J+1/2\) using their maximal couplings, and contract these
two spins to the normalized singlet. Retain the entire invariant
tensors and every representation matrix entry. All internal path
vertices have the complete two-valent contraction.

If both endpoint tensors have norm one, multiplication by
\(\sqrt{2(J+2)(J+1)^3}\) gives a gauge-invariant scalar of norm one:
integrating the five complete path holonomies gives the five factors
inverse to their dimensions. The original canonical vacuum makes it
a physical Fock-valued test. Only the direct link has label \(J+1\);
all other finite factors survive. At the tested endpoint, (5) has
the stated maximal spin, so (7) is an equality. This tests an
operator assertion; it changes no physical trace.

The physical electric derivative has coefficient \(1/\beta\).
Thus the sharp ratio relative to
\(\sum_j\|D_i^j\Psi/\beta\|^2\) is \(\beta^2\) times (7),
strictly between \(4\beta\) and \(9\beta/2\).
Relative to the principal \(2D_i^j/\beta\), it is strictly between
\(\beta\) and \(9\beta/8\). Replacing that derivative by its unscaled
version would give the wrong physical comparison.

## 4. Complete coherent tests at every spatial momentum

On the complete joint representation with every spatial link label
equal to \(J\), the same full-product calculation gives, for every
endpoint and color,
\[
\boxed{\begin{aligned}
&\frac1\beta K^{-1/2}
[D_i^jK_J-\beta(D_i^j\sum_e x_e)K_J]K^{-1/2}\Psi\\
&\qquad=-\frac{I_{J+2}(\beta)}{2(J+1)I_{J+1}(\beta)}
D_i^j\Psi.
\end{aligned}}
\tag{11}
\]
Every matrix entry and every fermionic input in that joint
representation is included. This identity constructs tests; it
does not change the physical Hilbert space or source.

Give every spatial link spin \(J/2\), retaining its entire matrix
with normalization \(\sqrt{J+1}\).
At each vertex couple the three opposite incoming/outgoing pairs
to spins \((J,J,J)\), then contract them to the normalized singlet.
At one marked vertex \(x\), use pair spins \((J-1,J,J)\).
Their normalized singlet exists for every integer \(J\ge1\).
The first pair spin makes that invariant tensor orthogonal to the
unmarked tensor. Incoming representations keep their dual spaces.

Contract all link and vertex tensors and multiply by the original
canonical vacuum. Call this test
\(|\text{defect at }x\rangle\).
The name describes an invariant tensor, not a physical source.
Complete link orthogonality gives
\[
\langle\text{defect at }x\mid\text{defect at }y\rangle
=\mathbf1_{\{x=y\}}.
\tag{12}
\]
Each integrated link contracts its two endpoint tensors. A differing
marked site leaves one orthogonal vertex contraction; identical
marked sites leave unit contractions at every vertex.

For every original momentum
\(\mathbf p\in(\mathbb Z/N\mathbb Z)^3\), the entire character sum
\[
|\mathbf p;\text{test}\rangle
=\frac1{N^{3/2}}\sum_x e^{-2\pi i\mathbf p\cdot x/N}
|\text{defect at }x\rangle
\tag{13}
\]
has norm one and that momentum. All translates occur.
At an unmarked vertex, (5) gives \(J\) for each of the three pairs;
at the marked vertex it gives \(3J,J,J\). Therefore
\[
\sum_{x,i,j}\|D_i^j|\mathbf p;\text{test}\rangle\|^2
=J(3N^3+2)>0.
\tag{14}
\]
This holds at every momentum for odd and even admitted periods.

Use the original normalized source
\[
\widehat\lambda_b^j(x)
=(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\lambda_b^j(x)]
(F_m^{\mathrm{can}})^{-1/2}.
\]
Apply this same complete map after every derivative in (11),
contract \((\gamma_0\gamma_i)_{ab}\), and sum every \(x,i,j,b\).
Linearity gives
\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}\widehat\lambda_b^j(x)
\frac1\beta K^{-1/2}
[D_i^jK_J-\beta(D_i^j\sum_e x_e)K_J]K^{-1/2}
|\mathbf p;\text{test}\rangle\right\|^2}
{\displaystyle\sum_a\left\|
\frac2\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\widehat\lambda_b^j(x)D_i^j|\mathbf p;\text{test}\rangle
\right\|^2}\\
&\qquad=
\frac{\beta^2}{16(J+1)^2}
\left[\frac{I_{J+2}(\beta)}{I_{J+1}(\beta)}\right]^2,
\qquad
\frac1{4596736}<\text{this ratio}<\frac1{4064256}.
\end{aligned}}
\tag{15}
\]
The complete numerator column is one scalar multiple of the complete
denominator column before squaring. No cross-site term is deleted.
The original density and pairing remain in the source; the ratio
is independent of the signed mass.

The lower bound follows from
\(I_{J+2}/I_{J+1}>2/67\) and \(J+1<16\beta\).
It is \(1/(1024\cdot67^2)=1/4596736\).
The upper bound uses
\(I_{J+2}/I_{J+1}<\beta/[2(J+2)]\) and
\[
J+2\ge16\beta,\qquad
J+1\ge16\beta-1\ge63\beta/4,
\]
giving \(1/(1024\cdot63^2)=1/4064256\).

### Nonzero denominator for the complex Fourier source

The differentiated coefficients of (13) need not be real.
The real-coefficient scalar CAR-square theorem is not applied to
them. Equation (15) is first a linear column identity.

For strictness use the original creation ordering. A creation output
is
\[
(F_m^{\mathrm{can}})^{1/2}
c^\dagger(\text{its entire coefficient row})
(F_m^{\mathrm{can}})^{-1/2}\Omega.
\]
The even vector \((F_m^{\mathrm{can}})^{-1/2}\Omega\) has positive
vacuum coefficient
\(\langle\Omega,(F_m^{\mathrm{can}})^{-1/2}\Omega\rangle\).
The one-particle contribution after creation is that coefficient
times the full row. Other particle numbers cannot cancel it.
The complete two creation-output rows have coefficient norm square
\(2\sum_{x,i,j}|D_i^j\Psi|^2\), by the complete Pauli trace,
also for complex coefficients.

The inherited full-density bounds are
\(e^{-24N^3}I\le F_m^{\mathrm{can}}\le e^{36N^3}I\).
They therefore imply
\[
\sum_a\left\|
\frac2\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\widehat\lambda_b^j(x)D_i^j|\mathbf p;\text{test}\rangle
\right\|^2
\ge
\frac{8e^{-60N^3}}{\beta^2}J(3N^3+2)>0.
\tag{16}
\]
The entire four-row norm is still used in (15). A physical test
vector has been chosen; no occupation is removed from an operator,
source or trace. The lower estimate (16) proves strictness only,
and is not a replacement for the actual-current normalization.

## 5. Full contacts and the remaining ordered thermal comparison

Equation (15) rules out a uniform vanishing relative estimate for
these complete principal columns at every momentum. It does not
assert that the actual propagated current columns are these tests.

The exact distinction already appears in the original electric mark:
\[
\begin{aligned}
&(F_m^{\mathrm{can}})^{-1/2}
\{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
(F_m^{\mathrm{can}})^{-1/2}\\
={}&2\widehat\lambda_b^j(x)D_i^j
+(F_m^{\mathrm{can}})^{-1/2}
\big(D_i^jF_m^{\mathrm{can}}[\lambda_b^j(x)]\big)
(F_m^{\mathrm{can}})^{-1/2}\\
&+2(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\lambda_b^j(x)]
\big(D_i^j(F_m^{\mathrm{can}})^{-1/2}\big).
\end{aligned}
\tag{17}
\]
Parentheses in the last two terms are derivatives of the complete
coefficient matrices. The derivative in the first term acts on the
subsequent vector. This is the full product rule, retaining both
source/density derivatives and their induced cubic terms.
The scalar spatial gauge weight cancels from this normalized
expression by equation (4) of the complete temporal-clover source;
the full fermionic derivatives do not.

The original current is consequently
\[
\begin{aligned}
T_{\chi_a}=T\Big[&
(F_m^{\mathrm{can}})^{-1/2}
F_m^{\mathrm{can}}[\sum_x\chi_a^B(x)]
(F_m^{\mathrm{can}})^{-1/2}\\
&+\frac1\beta\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\big(\text{the full right side of (17)}\big)\Big]T.
\end{aligned}
\tag{18}
\]
Its magnetic source and all electric connections/contacts remain.
Neither (7) nor (15) replaces (18) by its first derivative term.

There is also a separate placement issue. The actual boundary is
the two ordered terms in equation (3) of the
[complete momentum Gram](../momentum/complete_equal_momentum_thermal_gram.md),
equivalently equation (12) of
[the inherited sewing theorem](inputs/complete_middle_integration_and_thermal_gram.md).
The residual and its other kinetic factor have the entire
\(v_JF_m^{\mathrm{can}}[\lambda_b^j(x)]\) between them, and the two
outer factors are \((v_JF_m^{\mathrm{can}})^{1/2}\).
The second term has the reversed order. Both boundary characters,
both endpoint links, all spatial terms and both mixed leg products
remain. The numerator of (15) instead specifies a source map after
the relative residual at one cut; it is not that two-leg operator.

After the complete middle integration, the required numerator is still
\[
\sum_a\left\|
T^{(t-2)/2}
\big(\text{both complete ordered boundary legs}\big)_a
T^{(N-t-2)/2}\right\|_2^2,
\]
and its denominator is exactly
\[
\sum_a\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2
=N^3Z_Nc_2(t)>0.
\tag{19}
\]
Every equal-momentum pair of physical transfer states remains.
The endpoint optimum and coherent principal test do not evaluate
this current-weighted ratio. Neither arc is replaced by a pointwise
middle inverse, and no thermal clustering is inferred from
\(B_m^{-1}\). The integrated comparison remains open; no impossibility
of the physical bound is asserted.

The original Pfaffian polynomials, independent physical histories,
mass and Wilson contacts, signed numerator and determinant criteria,
Ward and the ledger are unchanged. Reviewed score:
\(1011/25=40.44\). New completion credit: zero.

## Exact verification and provenance

The companion program has one primary exact algebra group: original
Lie signs, complete two-representation Casimir spectra, exhaustive
product-coefficient cases, all-parameter rational inequalities, and
complete invariant tensors for both vertex types. Small-representation
checks test this algebra; they do not replace the physical cutoff or
lattice. All seven copied inputs match the exact PR #234 tree.
No interacting Haar integral, thermal current margin, signed endpoint
or determinant margin is evaluated.

Signed: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.

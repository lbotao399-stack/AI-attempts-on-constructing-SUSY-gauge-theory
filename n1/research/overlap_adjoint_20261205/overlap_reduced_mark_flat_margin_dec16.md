# A fixed reduced-strength flat margin without a terminal-rank loss

**Status.** Research note for issue #305, based on `main` at
`298c90719e78bae9a1403a05caed040e3254c0aa`.  This is an exact reduction
of the unrestricted normalization problem.  It does not prove the remaining
interacting estimates, close C14--C18, or change a score.

## 1. The bounded physical mark

Keep the complete physical terminal source `Q=Q_c`, the original massless
overlap operator `D`, terminal strength

```
x = 64/(N+32),        n = 12*32^4,        l = n/4 = 3*32^4.
```

For one fixed reduced strength `0<a<=1`, let `mu_a` be the exact auxiliary
terminal top law of `overlap_terminal_prediction_dec16.md`.  On `ker D=0`,
put

```
Y = Q Im(D^{-1}) Q*,
A_a = (1+i a x Y)^{-1},
m_a(U) = (1/4) Tr(1-Re A_a)
       = (1/4) Tr[(a x Y)^2(1+(a x Y)^2)^{-1}].                  (1)
```

On a kernel field use the continuous spectral extension: each infinite
frequency, equivalently each zero singular value of `A_a`, contributes one
inside the trace in (1).  Thus `0<=m_a<=l`, and exact kernels, accidental
kernels, charged copies, and terminal image multiplicities are retained.

The one-strength theorem already proved on main says

```
d(a) := E_mu_a m_a < 1 uniformly in N
       ==> sup_N Z_c/Z_0 < infinity.                              (2)
```

The strength is only used to measure the mark.  The physical answer remains
at full terminal strength.

## 2. An explicit flat margin

For a commuting flat connection, let `Delta(theta_0)` be the physical
temporal adjoint distance from thermal resonance.  On
`Delta(theta_0)>=h`, the exact flat estimate on main gives

```
N sigma_min(D_flat) >= a_h,
a_h = 2h/[pi sqrt(2 sqrt(5)(sqrt(5)+1))].                         (3)
```

It is uniform in all three spatial holonomies.  Hence

```
x ||Y_flat||_op <= K_h := 64/a_h.                                (4)
```

Choose once and for all

```
a = 1/(4 K_h sqrt(l)) = a_h/(256 sqrt(l)).                        (5)
```

This number is positive and independent of `N`.  Since
`t^2/(1+t^2)<=t^2`, equations (1), (4), and (5) give the uniform flat
margin

```
m_a(U_flat) <= l(a K_h)^2 = 1/16.                                (6)
```

For `h=pi/3`,

```
a_h = 0.1752437040...,
a   = 3.8595962... * 10^(-7),
K_h = 365.2057023... .                                           (7)
```

The small value of `a` is admissible because it is fixed across the whole
cutoff sequence.  It is not a sequence tending to zero.

## 3. Rank cancellation in the perturbative residual

For `g(t)=t^2/(1+t^2)` on `t>=0`,

```
sup |g'(t)| = 9/(8 sqrt(3)).                                     (8)
```

Mirsky's trace inequality for singular values therefore gives, for any two
finite Hermitian matrices `Y,Z` of terminal dimension `n`,

```
|m_a(Y)-m_a(Z)|
 <= [9a/(32 sqrt(3))] ||x(Y-Z)||_1
 <= [9a sqrt(n)/(32 sqrt(3))] ||x(Y-Z)||_HS.                     (9)
```

Substituting `n=4l` and (5) cancels the terminal rank exactly:

```
|m_a(Y)-m_a(Z)| <= C_h ||x(Y-Z)||_HS,
C_h = 9 a_h/(4096 sqrt(3)).                                     (10)
```

At `h=pi/3`, `C_h=2.223...*10^(-4)`.  Thus this route does not require
an error of order `1/n` per terminal row.  The earlier large-rank
Hilbert--Schmidt obstruction is replaced by one fixed physical residual.

## 4. A direct unrestricted supplier

Let `H_sharp(U)` be any measurable commuting flat comparator that retains
all three spatial flat angles and the physical temporal Polyakov angle.  Let
`f(U)` be a measurable cutoff with `0<=f<=1`, supported on
`Delta(theta_0)>=h`.  Define

```
b_a = E_mu_a[(1-f)m_a],
k_a = E_mu_a[f m_a ; ker D != 0],
e_a^2 = E_mu_a[f ||x(Y-Y_flat(H_sharp))||_HS^2 ; ker D=0].       (11)
```

These quantities use the auxiliary top law at the single fixed strength (5),
not a soft external probe.  Cauchy--Schwarz, (6), and (10) give

```
d(a) <= 1/16 + b_a + k_a + C_h e_a.                              (12)
```

Consequently, for some fixed `epsilon>0`,

```
b_a + k_a + C_h e_a <= 15/16-epsilon                            (13)
```

is a sufficient unrestricted normalization estimate in the original vacuum
units.  It separates exactly the three known obstructions:

* `b_a` is the bounded mark carried by thermal resonance and its transition
  region;
* `k_a` retains every safe-event topological or accidental kernel and all its
  terminal saturation;
* `e_a` is the complete physical-source perturbative residual, including the
  transported blocking rows.

No global fine gap and no uncompressed inverse-square expectation is needed.

## 5. Conditional variance and the perturbative interface

Let `G` contain the comparator data, `f`, and the kernel indicator.  On the
invertible stratum set `R=x(Y-Y_flat(H_sharp))`.  Because
`f 1_{ker D=0}` and `Y_flat` are `G`-measurable, the exact Hilbert-space
Pythagorean identity is

```
e_a^2
 = E[f ||xY-E[xY|G]||_HS^2 ; ker D=0]
 + E[f ||E[xY|G]-xY_flat(H_sharp)||_HS^2 ; ker D=0].             (14)
```

Here `xY` is extended by zero on the kernel stratum before taking the
conditional expectation; the displayed kernel indicator removes that
extension from both terms.

The first term is the conditional variance.  The second is the variance of
the discarded conditional mean relative to the flat predictor; it is not
deleted.  The one-power variance and prediction inequalities may therefore
be used on (14) without the forbidden loss of conditional means.

The flat charged first-variation cancellation in #611 identifies a possible
one-/two-loop starting point, but it does not by itself bound (14): the
variation of the transported physical rows and a uniform remainder under the
complete gauge law are still required.  An extensive clipped-pressure error
does not bound `b_a`, `k_a`, or `e_a`.  The translated `beta^(-3/50)` gain is
useful only if the corresponding cyclic control reaches the fixed residual
in (13); a persistent noncontact term still needs at least `beta^(3/50)`
cyclic growth at fixed relative strength.

The accompanying checker verifies (1), (6), (8)--(10), the numerical
constants, and the conditional-variance identity on finite complete
matrices.  It does not sample the interacting gauge law and supplies no
estimate in (13).

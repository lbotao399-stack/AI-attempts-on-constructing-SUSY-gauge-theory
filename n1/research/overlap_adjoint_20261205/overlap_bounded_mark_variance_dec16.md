# A bounded scalar variance gate for unrestricted terminal normalization

**Status.** Research note for issue #305, based on `main` at
`ff2dd4e66b1200e422df48cbd2035f77f14ac030`.  This refines the fixed
reduced-strength margin of #613.  It is an exact reduction, not the missing
interacting estimate.  It does not close C14--C18 or change a score.

## 1. Replace the inverse residual by the terminal mark itself

Retain the complete physical terminal source, all transported rows, and the
exact auxiliary terminal top law `mu_a` at the single fixed strength chosen in
`overlap_reduced_mark_flat_margin_dec16.md`:

```
l = 3*32^4,
a = a_h/(256 sqrt(l)),
a_h = 2h/[pi sqrt(2 sqrt(5)(sqrt(5)+1))].                         (1)
```

For every field, including fields with exact kernels, the auxiliary terminal
quadratic obeys the terminal circle identity `Re A_a=A_a A_a*`, with zero on
its kernel, and the physical mark is

```
m_a(U) = (1/4) Tr(1-Re A_a(U)),          0 <= m_a <= l.           (2)
```

On an invertible field this equals

```
(1/4) Tr[(a x Y)^2(1+(a x Y)^2)^(-1)],
Y = Q_c Im(D^(-1)) Q_c*.
```

On a kernel field the zero terminal singular values contribute directly to
(2); no inverse is used.  The exact one-strength theorem says that a uniform
strict bound `d(a)=E_mu_a m_a<1` closes the fixed-resolution normalization.

Let `H_sharp(U)` retain the three spatial flat holonomies and the physical
temporal Polyakov angle.  Let `f`, with `0<=f<=1`, be measurable with respect
to the comparator data and supported on temporal distance at least `h` from
thermal resonance.  Write

```
m_flat(U) = m_a(H_sharp(U)).
```

The reviewed flat estimate from #613 is

```
f m_flat <= f/16.                                                 (3)
```

Define the scalar terminal discrepancy

```
z(U) = m_a(U)-m_flat(U)
     = (1/4) Tr Re[A_a(H_sharp(U))-A_a(U)].                       (4)
```

Equation (4) is defined on every field, including topological and accidental
kernels, and obeys `-l<=z<=l`.  It therefore has every moment at fixed
terminal resolution.  This removes the possible inverse-moment divergence of
the Hilbert--Schmidt `Y-Y_flat` residual in #613.

## 2. Exact one-power conditional decomposition

Let `G` be any conditioning sigma-algebra containing `H_sharp` and `f`, and
put

```
z_bar = E_mu_a[z | G],
v_a = E_mu_a[f (z-z_bar)^2],
q_a = E_mu_a[f z_bar^2],
b_a = E_mu_a[(1-f)m_a].                                         (5)
```

Because `f` is `G`-measurable, conditional orthogonality gives the exact
identity

```
E_mu_a[f z^2] = v_a+q_a.                                        (6)
```

The term `q_a` is the square of the discarded conditional mean.  It is kept,
not absorbed into or deleted from the conditional variance `v_a`.

Using `z<=z_+`, Cauchy--Schwarz, (3), and (6),

```
d(a)
 = E[(1-f)m_a] + E[f(m_flat+z)]
 <= b_a + 1/16 + E[f z_+]
 <= b_a + 1/16 + sqrt(v_a+q_a).                                  (7)
```

Consequently the direct bounded supplier

```
b_a + sqrt(v_a+q_a) <= 15/16-epsilon                             (8)
```

for fixed `epsilon>0` proves `d(a)<=1-epsilon` and hence the original-vacuum
normalization bound.  This is one scalar second moment under one power of the
actual auxiliary density.  It is not a two-history density ratio.

The conclusion can be returned explicitly to the full-strength unrestricted
top law.  Put

```
C_epsilon = 1+(1-epsilon) max{
    a^(-2)/epsilon,
    a^(-2l)/(l-1+epsilon)}.                                      (9)
```

The sharp endpoint inequality for the one-strength polynomial gives
`Z_c/Z_0<=C_epsilon`.  In the full-strength law let `u_i`, once per quartet,
be the terminal singular values.  The exact vacancy identity is
`E_mu_c product_i u_i^2=Z_0/Z_c`.  Since the product lies in `[0,1]`,

```
P_mu_c{product_i u_i^2 >= 1/(2 C_epsilon)}
 >= 1/(2 C_epsilon-1).
```

Every factor is at least its product, so (8) proves the direct fixed-threshold
event

```
P_mu_c{sigma_min(A_c) >= 1/sqrt(2 C_epsilon)}
 >= 1/(2 C_epsilon-1).                                          (10)
```

Both constants are positive and independent of `N`.  They are extremely
small because the endpoint estimate permits all polynomial weight at degree
`l`; no numerically useful size is claimed.

An alternative prediction form follows from
`z_+<=|z-z_bar|+(z_bar)_+`:

```
d(a) <= 1/16+b_a+sqrt(v_a)+E[f(z_bar)_+].                        (11)
```

Equations (8) and (11) expose separately what a variance estimate and a
conditional prediction estimate must supply.

## 3. Obstruction tests

* **Thermal resonance.**  The complete mark in the resonant and transition
  region is exactly `b_a`.  It is bounded by `l` pointwise but is not replaced
  by an unweighted resonance probability.
* **Accidental and topological kernels.**  On every exact kernel `A_a` has the
  corresponding zero terminal directions.  Their full quartet and image
  multiplicities enter `m_a`, hence `z`, `v_a`, and `q_a`; there is no
  separate null-set assumption.
* **Charged-sector saturation.**  The trace in (2) includes every terminal
  charged copy.  The scalar reduction does not divide by a fine spectral
  multiplicity or remove saturated source rows.
* **Heavy near-zero tails.**  Although `Y` can have divergent higher moments,
  `z` is bounded by `l`.  Thus (6) is always finite and does not require a
  Wegner estimate merely to be well-defined.

The price is scientific rather than algebraic: neither `b_a` nor the scalar
second moment in (8) is currently bounded uniformly under the complete law.
The extensive clipped-pressure error does not control them.  Likewise the
translated `beta^(-3/50)` gain is useful only if cyclic control reaches the
fixed scalar margin; a persistent noncontact term at fixed relative strength
still requires at least `beta^(3/50)` cyclic growth.

## 4. Perturbative and chiral interface

On the invertible safe stratum, #613 still gives

```
z_+ <= C_h ||x(Y-Y_flat)||_HS,
C_h = 9a_h/(4096 sqrt(3)).                                      (12)
```

Equation (12) is optional: the primary variables (4)--(11) remain bounded on
kernels.  The exact flat charged first-variation cancellation in #611 can be
used to attack the conditional prediction `z_bar`, while the one-power
variance inequalities can attack `v_a`.  A valid one-/two-loop proof must
also include the variation of the transported physical rows and a uniform
remainder under the complete gauge law.  The conditional-mean square `q_a`
cannot be inferred from `v_a` and is not discarded.

The accompanying program checks the mark and discrepancy identities, (6)--(8)
and (11), exact terminal-circle kernel blocks, the finite constants, and the
bounded-variable and product steps in (10).  It does not independently replay
the inherited sharp endpoint polynomial inequality defining `C_epsilon`, does
not sample the interacting gauge law, and supplies no estimate in (8).

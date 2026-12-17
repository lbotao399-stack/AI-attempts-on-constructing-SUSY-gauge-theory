# A visibility-weighted gate for unrestricted terminal normalization

**Status.** Research note for issue #305, based on `main` at
`90391b4e5a51ed61ef6d216ff67112d6cfe70da7`.  This note supplies an exact
reduction, not the missing probability estimate.  It makes no score claim and
does not close C14--C18.

## 1. Exact spectral visibility

Work under the unrestricted terminal top law in the original massless vacuum
units.  Let `D` be the massless overlap operator and let `Q=Q_c` be the actual
terminal block source, normalized by `QQ*=1`.  Put `P=Q*Q` and

```
x = 64/(N+32).
```

On the event `ker D=0`, the overlap circle identity gives

```
K = D^{-1}-1,       K*=-K,       Im(D^{-1})=-iK.                 (1)
```

For every distinct eigenvalue `0<v<1` of `D*D`, let `Pi_v` be its complete
spectral projection and set

```
tau_v = Tr(P Pi_v).                                                (2)
```

This definition retains all degeneracies, charged copies, and image
multiplicities.  The nonnegative random variable

```
S(U) = x^2 sum_{0<v<1} ((1-v)/v) tau_v                            (3)
     = x^2 Tr(P K K*)
     = x^2 ||QK||_HS^2
```

is therefore an exact physical-source-weighted low-spectrum sum.  Extend
`S(U)=0` on `ker D != 0`; the kernel event will always be charged separately.
The equality
follows from the normality of `D` and `|z^{-1}-1|^2=(1-|z|^2)/|z|^2` on the
overlap circle `z+conj(z)=2|z|^2`.

The exact terminal quadratic is

```
A(U) = (1+i x Y(U))^{-1},
Y(U) = Q Im(D^{-1}) Q* = -i QKQ*.                                 (4)
```

Since `Y=Y*` and `Q*` is an isometry,

```
x^2 ||Y||_op^2 <= x^2 ||Y||_HS^2 <= S(U),                         (5)
sigma_min(A) = 1/sqrt(1+x^2 ||Y||_op^2) >= 1/sqrt(1+S(U)).        (6)
```

No comparison measure, soft probe, or determinant truncation enters (1)--(6).

## 2. Candidate direct supplier for the two-list gate

For every fixed `R>0`, Markov's inequality applied only on `ker D=0` gives

```
P_mu_c(sigma_min(A) >= 1/sqrt(1+R^2))
 >= 1 - P_mu_c(ker D != 0)
      - E_mu_c[S(U); ker D=0]/R^2.                                (7)
```

Consequently, for fixed `0<epsilon<=1`, the single uniform estimate

```
P_mu_c(ker D != 0) + E_mu_c[S(U); ker D=0]/R^2 <= 1-epsilon       (8)
```

at fixed positive `R,epsilon` supplies the required positive-probability
terminal event in the unrestricted top law.  Combining (7) with the exact
vacancy identity, whose quartet count is `l=3*32^4` (the complex terminal
dimension is `12*32^4`), gives the sharper direct partition-ratio consequence

```
Z_c/Z_0 <= epsilon^(-1) (1+R^2)^(3*32^4).                        (9)
```

Indeed `Z_0/Z_c=E_mu_c product_i u_i^2`, and on the event in (7) every
quartet singular value obeys `u_i^2 >= (1+R^2)^(-1)`.

Thus (8), rather than a uniform lower bound on every quartet, is a
comparator-free target stated entirely in the physical units and physical
source of the problem.

## 3. Relation to the global fine-gap mark

If every nonzero overlap singular value is at least `a/N`, then

```
S(U) < 64^2 rank(Q)/a^2.                                         (10)
```

The converse is false and should not be imposed: a very small quartet with
`tau_v=0` is invisible to the terminal quadratic.  Hence a global fine-gap
event is sufficient but strictly stronger than the physical gate.

For an ideal untranslated block average of side `b`, the flat Fourier
visibility is

```
F_b(p) = product_mu |sin(b p_mu/2)/(b sin(p_mu/2))|^2,            (11)
```

with the continuous value one assigned to a zero component.  For fixed
infrared mode labels below the first form-factor zero it remains of order one,
and it vanishes at aliases `p_mu=2 pi k/b` when `k` is not divisible by `b`.
Formula (11) is only a flat diagnostic.  In the interacting problem the tree
transports and the complete gauge law remain inside the exact weights (2).

## 4. Obstruction tests and the next analytic target

* **Thermal resonance and exact kernels.**  Exact kernels are paid for by the
  first term in (8), without division by a small singular value.  A resonant
  near-kernel is charged in the second term with its actual source visibility.
* **Accidental kernels.**  The kernel event is undivided.  Accidental near-zero
  quartets enter with the trace over their complete degenerate eigenspace, so a
  favorable basis choice cannot hide them.
* **Charged-sector saturation.**  `tau_v=Tr(P Pi_v)` adds coincident charged
  quartets and all image multiplicities.  No rank-one replacement is made.
* **Perturbative running and chirality.**  The exact flat first-variation
  cancellation proved in #611 removes the linear non-toron response of the
  lowest charged cluster.  Equations (3) and (8) identify the next useful
  object as a quadratic, source-filtered Fourier sum.  A one- or two-loop
  argument is useful only if its remainder is uniform under the complete
  physical gauge law; an operator-norm Taylor remainder with the flat
  `Theta(N^{-2})` cluster gap is not such a bound.
* **Known non-suppliers.**  An extensive clipped-pressure error does not
  control (3) for an individual low quartet.  The translated
  `beta^(-3/50)` gain does not by itself prove (8).  Any prediction estimate
  used here must retain the variance of discarded conditional means.  A
  persistent noncontact term at fixed relative strength still requires at
  least `beta^(3/50)` cyclic growth.

The remaining genuine task is therefore a uniform expectation bound for the
physical quadratic sum (3), together with the exact-kernel probability, under
the unrestricted top law.  The accompanying script checks the finite
algebraic identities and the flat filter only; it is not evidence for that
uniform probabilistic estimate.

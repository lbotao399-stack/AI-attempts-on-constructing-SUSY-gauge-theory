# Kernel-safe flat-circle budget for unrestricted normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`cb23a74cf4e3e1ac3688531bce201943195280d6`.

**Status.** This note gives an exact flat-comparator decomposition of the
fixed-strength bounded terminal mark. It keeps the signed prediction and the
positive chiral variance in one scalar supplier and retains every discarded
conditional mean. It is an exact reduction, not the missing interacting
estimate; it closes no C14--C18 gate and changes no score.

## 1. Two terminal-circle matrices

Use the exactly equivalent translated-origin physical law of #616, the
averaged-holonomy comparator of #617, and the origin-aligned terminal frame
of #618. On a sample `(s,U)` let

```
A=R_s^* A_s(U) R_s,
B=R_s^* A_s(H_av(U)) R_s.                                      (0)
```

Exact translation covariance of the complete row map on a constant flat
background, including the thermal seam sign in `R_s`, makes the second
matrix in (0) independent of `s`. Thus `B` remains measurable after the
origin label is forgotten. It is the terminal circle matrix evaluated on the
averaged flat holonomy, not a new source or a soft probe.
Both act on the same complete terminal space and satisfy, including kernel
blocks,

```
Re A=A^*A=AA^*,       Re B=B^*B=BB^*,       ||A||,||B||<=1.      (1)
```

Write

```
m(A)=(1/4)Tr(1-Re A)=(1/4)||1-A||_HS^2.                         (2)
```

On the regular safe chart of #617, `m(B)<=1/16`. Outside it the complete
actual mark remains in the bounded bad-region term below. No inverse of `A`
or `B` is used.

## 2. Exact comparator identity

Put `Delta=A-B`. Expanding the square in (2) gives the pointwise identity

```
m(A)=m(B)
     -(1/2) Re Tr[(1-B)^* Delta]
     +(1/4)||Delta||_HS^2.                                      (3)
```

Let `G` contain the comparator data and let

```
M=E[A|G],
V=E[(A-M)^*(A-M)|G].                                            (4)
```

Conditional orthogonality turns (3) into

```
E[m(A)|G]=m(B)
 -(1/2) Re Tr[(1-B)^*(M-B)]
 +(1/4){||M-B||_HS^2+Tr V}.                                    (5)
```

Thus the prediction is needed only in the signed scalar pairing in (5), not
as a norm bound by itself. The final brace is the exact positive chiral
variance plus conditional-mean square.

Let `f` be the safe chart cutoff of #617 and define

```
b=E[(1-f)m(A)],
P=-(1/2)E f Re Tr[(1-B)^*(M-B)],
Q=(1/4)E f {||M-B||_HS^2+Tr V}.                                (6)
```

Then

```
d_0=E m(A) <= b+1/16+P+Q.                                      (7)
```

Consequently the single scalar supplier

```
b+P+Q <= 15/16-epsilon                                         (8)
```

implies `d_0<=1-epsilon`. The one-strength theorem of #614 then
gives a fixed positive threshold and a fixed positive probability for the
least singular value of the actual full-strength terminal quadratic in its
own unrestricted law.

For a sign-free sufficient estimate, (2) and `m(B)<=1/16` give

```
P <= (1/4) sqrt(E[f||M-B||_HS^2]),                              (9)
```

but (9) discards a potentially useful chiral sign. Equation (8), rather than
(9), is the primary perturbative target.

## 3. Conditioning does not change the combined supplier

Let `G_0` be coarser than `G_1`, with `B` and `f` measurable in `G_0`, and
write `M_i,V_i` for (4). The tower property gives

```
E f Re Tr[(1-B)^*(M_1-B)]
 =E f Re Tr[(1-B)^*(M_0-B)],                                   (10)
```

while conditional Pythagoras gives

```
E f {Tr V_0+||M_0-B||_HS^2}
 =E f {Tr V_1+||M_1-B||_HS^2}.                                 (11)
```

Every discarded conditional-mean variance therefore transfers exactly
between the two positive terms in (11); neither `P+Q` nor the required
margin changes. At the finest physical conditioning, `Tr V_1` is supplied
by the connected four-gluino identity only after retaining its separate
index-covariance bilinear, as in #618. Forgetting the translated-origin label
adds its positive mean variance to (11), not to a fixed-source quartic.

## 4. Chiral first variation and loop interface

First condition on the complete gauge field `U` and comparator data while
forgetting only the translated-origin label. The conditional origin weights
are the physical weights `p_s(U)/sum_r p_r(U)`. Hence

```
M(U)=E[A_s|U],
Tr V(U)+||M(U)-B(U)||_HS^2
 =E[||A_s-B(U)||_HS^2|U].                                     (12)
```

At a safe commuting flat field every aligned `A_s` equals `B`, so the
quadratic integrand on the right of (12) has zero first variation. The exact
density-weighted origin average and comparator theorem of #616--#617 say
that `m_bar(U)-m(B(U))` has zero first variation in every link direction.
Applying (5) at this precise conditioning level therefore shows that its
signed scalar pairing also has zero first variation. For any coarser
conditioning, only the integrated invariances (10)--(11) are asserted.
There is no fieldwise derivative claim for the global interacting quantities
`P`, `Q`, `M-B`, or `V`.

This is the appropriate interface for a one- or two-loop calculation:
calculate the scalar Hessian of `P+Q` under the complete physical source,
including transported-row derivatives and the index-covariance bilinear,
and bound the integrated remainder under the same interacting law. A
classical-dimension estimate or an extensive clipped-pressure error does not
supply (8). The translated `beta^(-3/50)` gain helps only if cyclic control
reaches this fixed scalar; a persistent noncontact contribution at fixed
relative strength still needs at least `beta^(3/50)` cyclic growth.

Thermal resonance and chart transitions remain exactly in `b`. Exact and
accidental kernels are included by (1)--(5). Charged sectors and all terminal
image multiplicities occur in the full traces in `P` and `Q`; no charged row
is removed by the scalar first-variation cancellation. Since all circle
matrices are contractions at fixed terminal dimension, every term in (6) is
bounded even when inverse moments diverge.

Replay:

```sh
python3 -I -B check_overlap_flat_circle_budget_dec17.py
```

The checker verifies (1)--(5), the safe bound (9), two-level invariance
(10)--(11), kernel blocks and unitary frame invariance on finite complete
matrices. It does not evaluate the interacting gauge integral or bound the
one-/two-loop remainder.

The new algebra is precisely a polarization refinement of the bounded scalar
discrepancy in #614, combined with the total-variance transfer exposed in
#618. Its additional use is preservation of the signed scalar cancellation;
it is not a new terminal-circle theorem or an interacting estimate.

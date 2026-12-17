# Cyclic Fourier obstruction for the relative-origin Fisher budget

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, unrestricted normalization. Human operator Li Botao.
OpenAI Codex `/root`, 17 December 2026. Input main
`da721cb99ea0844762a7eb33b17610093454a084`.

**Status.** This note diagonalizes the relative-origin Fisher curvature of
#621 on the exact cyclic group of translated physical blocking origins. It
proves that origin averaging removes only the zero character and supplies no
decay for a persistent nonzero block-alias response. This is an exact
obstruction and perturbative target, not an interacting bound; it closes no
C14--C18 gate and changes no score.

## 1. Exact origin-character identity

Let

```
G=(Z/cZ)^4,       |G|=c^4,       c=3^j,
lambda_s[B]=d[log p_s(exp(tB)H)]/dt at t=0,                    (1)
```

where `H` is a safe commuting flat field and `p_s` is the complete physical
top density for translated origin `s`. The derivative includes every
transported physical row. Define

```
lambda_hat(k)=|G|^(-1) sum_s exp(-2 pi i k.s/c) lambda_s,
k in G.                                                         (2)
```

Finite-group Parseval gives the exact Fisher decomposition

```
I_orig[B]=Var_s(lambda_s[B])
         =sum_{k in G, k!=0}|lambda_hat(k)[B]|^2.               (3)
```

Thus the common score is exactly the zero character and cancels, consistently
with #621. Every nonzero origin character contributes positively.

## 2. Relation to fine translation and block aliases

The physical covariance of #616 is

```
p_s(U)=p_0(T_(-s)U).
```

Differentiating at the translation-invariant flat field gives

```
lambda_s[B]=lambda_0[T_(-s)B],
lambda_(s+t)[B]=lambda_s[T_(-t)B].                              (4)
```

After complexifying the tangent space, if `B` is a fine-translation
eigenmode with `T_t B=chi(t)B`, then `lambda_s[B]` has the inverse origin
character `chi(-s)` (equivalently the same momentum up to sign convention).
Since the origin label is periodic modulo `c`, either

```
chi(c e_mu)=1 for every direction mu,
```

or the response vanishes. Hence a fixed-origin physical score can respond at
first order only to the exact block-alias momenta

```
q_mu=2 pi k_mu/c,       k_mu in Z/cZ.                            (5)
```

Origin averaging kills their linear contribution when `k!=0`, as in
#615--#617, but (3) squares and retains their complete response.

## 3. No decay from origin averaging alone

For any nonzero character on the odd group `G`, take the real score pattern

```
lambda_s=a Re exp(2 pi i k.s/c).                                (6)
```

It has zero origin mean and

```
I_orig=a^2/2,                                                    (7)
```

independently of `c`. More generally, mutually distinct real character pairs
add their squared amplitudes in (3). Therefore neither the `c^4` origin
average nor the scalar first-variation cancellation implies that
`I_orig` tends to zero. A persistent noncontact block-alias score is a direct
order-one obstruction to the Fisher supplier in #621.

The pattern (6) is an algebraic diagnostic character pattern, not a claim
that any Wilson/overlap physical density `p_s` realizes it. It proves only
that origin averaging by itself cannot imply decay. A physical obstruction
requires proving that the corresponding `lambda_hat(k)` persists for the
actual complete transported source.

The exact perturbative task is now spectral: prove sufficient decay of every
nonzero physical score coefficient `lambda_hat(k)` and a summable bound on
their total power in (3), with a cutoff-uniform nonlinear remainder under the
common interacting gauge density. Classical dimensions do not supply this.
A one-/two-loop calculation may identify the coefficients, but it must keep
the transported rows, thermal seam, full physical top density, and all
charged/image multiplicities. The extensive clipped-pressure error does not
bound one character. The translated `beta^(-3/50)` gain helps only if cyclic
control reaches the sum in (3); a persistent fixed-relative-strength
noncontact character still requires at least `beta^(3/50)` cyclic growth.

Thermal resonance and chart/positive-density exits remain in the enlarged
bad-region mark of #620--#621. Exact and accidental terminal kernels use the
global bounded identity of #619. Equation (3) is local at a positive flat
point and makes no claim about the probability of those complements.

Replay:

```sh
python3 -I -B check_overlap_origin_fisher_fourier_dec17.py
```

The checker implements exact arithmetic in `Q(omega)`, `omega^2+omega+1=0`,
on the physical first nontrivial origin group `(Z/3Z)^4`. It verifies
Parseval, (3), removal of only the zero character, and a persistent nonzero
character fixture. It does not calculate the Wilson/overlap physical score
coefficients or sample the interacting law.

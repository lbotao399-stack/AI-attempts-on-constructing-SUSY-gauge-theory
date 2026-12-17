# Exact vanishing of the flat charged first variation

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, C18 clause 3. Li Botao, human operator. OpenAI Codex,
16 December 2026. Input main
`e4588bf17fd1ecb489b46f4a9473e5a046e9b6e8`.

Concurrent PR [#600](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/600)
reports numerically that the first-order displacement of the lowest charged
quartets about a flat toron vanishes. This note proves that cancellation
exactly, identifies the finite-dimensional second-order remainder, and
records why the resulting deterministic estimate is not uniform in the
cutoff. It does not claim the interacting fine-gap event.

## 1. Setting and selection rule

Let `U_theta` be a commuting flat `SU(2)` connection with fundamental
links `exp(i theta_mu sigma_3/N)`. Use the complete adjoint half-overlap
operator `D_theta`, periodic gauge and spatial spin, and antiperiodic
temporal spin. The adjoint colour weights relative to `sigma_3` are
`q=0,+1,-1`, normalized so the corresponding background adjoint phases
are `2q theta_mu/N`. Use the same normalization for the perturbing weights
`r=0,+1,-1`. Translation and the Cartan action decompose the fine space
into sectors `(q,p)`.

Let

$$
 G(U)=D(U)^*D(U)=\operatorname{Re}D(U).                         \tag{1}
$$

The second equality is the exact overlap-circle identity. The Wilson
kernel is uniformly gapped on the admitted collar, so `G` is real analytic
in every finite collection of link coordinates there.

Consider a differentiable link path

$$
 U_{x,\mu}(t)=\exp\!\big(it A_\mu(x)\big)U_{\theta,\mu}.       \tag{2}
$$

Resolve `A` into Fourier momentum `k` and Cartan weight
`r in {0,+1,-1}`. Equivariance of the Wilson operator, its sign, and (1)
implies the exact selection rule

$$
 G'(0)_{(q',p'),(q,p)}=0
 \quad\hbox{unless}\quad q'=q+r,\qquad p'=p+k.                 \tag{3}
$$

No expansion of the sign function is required: its Frechet derivative
intertwines every symmetry that intertwines the original analytic map.

Assume the lowest charged cluster is

$$
 E=E_{(+1,p_*)}\oplus E_{(-1,-p_*)},                           \tag{4}
$$

including its full four-complex-dimensional chiral-adjoint multiplicity
on each side, and also write `E` for its orthogonal projector. Remove the neutral zero Fourier mode from the Cartan
perturbation,

$$
 \widehat A_{\mu,0}(0)=0\quad\hbox{for every }\mu.             \tag{5}
$$

Then

$$
 \boxed{\qquad E G'(0)E=0.\qquad}                              \tag{6}
$$

Indeed a diagonal block in (4) requires `r=0,k=0`, which (5) removes.
An off-diagonal block would require `r=+2` or `r=-2`; no single adjoint
gauge perturbation has that weight. Thus every eigenvalue in the cluster
has zero first derivative, including the whole degenerate perturbation
matrix. A constant Cartan perturbation is precisely a displacement of the
toron coordinate and is not covered by (6).

This cancellation occurs before blocking and preserves the physical source.
It is stronger than cancellation only after Gaussian averaging.

## 2. Exact local second-order bound

Write

$$
 G(t)=G(0)+tG_1+t^2R(t),\qquad G_1=G'(0),                       \tag{7}
$$

and let `delta` be the distance from the common eigenvalue `v_*` of the
cluster (4) to the rest of the spectrum of `G(0)`. Suppose

$$
 \|tG_1+t^2R(t)\|_{\rm op}\le\delta/4.                         \tag{8}
$$

The Schur complement on `E` and (6) give, for every eigenvalue `v(t)`
continuing the cluster,

$$
 \boxed{\quad
 |v(t)-v_*|\le
 t^2\|R(t)\|_{\rm op}
 +{4\over\delta}\|tG_1+t^2R(t)\|_{\rm op}^2 .\quad}          \tag{9}
$$

To prove (9), the complementary resolvent in the spectral window of
radius `delta/2` has norm at most `4/delta` under (8). The direct cluster
block of the perturbation is `t^2 E R(t)E` by (6); the two off-diagonal
blocks give the second term in (9). Weyl's inequality first places every
continued cluster eigenvalue in that window.

## 3. The uniformity obstruction

For the thermal flat symbol, both `v_*` and the separation from the next
low momentum band are of order `N^{-2}` on a fixed compact subset of the
flat-toron region where (4) stays isolated and the scaled separation
coefficient is bounded below. Thus `delta=Theta(N^{-2})`, and the
denominator in (9) has

$$
 \delta^{-1}=O(N^2).                                             \tag{10}
$$

The admitted collar and the extensive pressure estimates do not force
the full operator perturbation in (8) to be `o(N^{-2})`. Therefore (6)
does **not** turn the ordinary operator-norm Taylor estimate into a
cutoff-uniform bound for the fine-gap event. A successful perturbative
proof must estimate the quadratic Fourier sum directly, with its running
coupling and a bounded remainder, rather than insert the global norm into
(9).

The one-loop computation on concurrent #600 finds a logarithmic quadratic
sum. That numerical result is consistent with (6)--(10), but it is not
imported as a theorem here. In particular, neither the extensive clipped
pressure error nor the `beta^(-3/50)` translated gain controls the one
low quartet through (9).

## 4. Obstruction tests and scope

* At thermal resonance, `v_*=0`; (6) still holds after the toron coordinate
  is separated, but invertibility is absent and no fixed-gap conclusion
  follows.
* Accidental kernels or accidental level crossings away from the isolated
  flat charged cluster are not controlled. There `delta` can vanish and
  (9) is unavailable. Such fields remain charged to the kernel and
  low-quartet lists of #610 and require a separate top-law estimate.
* A neutral constant Cartan mode makes `E G'(0)E` nonzero. This is the
  physical toron displacement and confirms that removing it is essential,
  not a gauge choice that can be silently discarded.
* Charged perturbations cannot connect the two lowest charged weights at
  first order, but do contribute through neutral intermediate states at
  second order. Hence charged-sector saturation is retained.

The accompanying complete-matrix checker builds the adjoint half-overlap
on a `2^4` thermal lattice, verifies the eight-dimensional lowest cluster
at the chosen charged flat minimum and its gap, checks quadratic central-difference scaling for random
non-toron perturbations, and verifies a nonzero linear response for a
constant Cartan toron displacement. These are finite diagnostics of the
exact selection rule, not an interacting gauge integral.

Replay:

```sh
python3 -I -B n1/research/overlap_adjoint_20261205/check_overlap_flat_first_variation_dec16.py
```

The missing supplier remains a uniform bound on the quadratic Fourier sum
and its higher-order remainder in the unrestricted terminal top law. No
C14--C18 completion or score change is claimed.


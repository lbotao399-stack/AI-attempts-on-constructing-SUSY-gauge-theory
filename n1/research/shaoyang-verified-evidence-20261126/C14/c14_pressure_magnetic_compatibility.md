# C14: two actual signed-transfer suppliers and their distinct scope

The authenticated [magnetic source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3edefc6c293e92c7f82f6f2c3e5cf6f7b8b33a4a/n1/research/october_ym_majorana_20261124/wilson/signed_window/magnetic_ward_time_bound.md), blob 84aa097121964853b2a71e71bc6bc1054da2a552, uses the original signed transfer on the negative mass cap. For profiles of bounded slice norm and engineering operator `F_cell/g`, it pays a common `O(B)` upper envelope for the separated coherent-adjoint pairing, where `B=1+(1/n+1/V) log β`. It explicitly attaches `a⁻²` to each dimensionful row, yielding only `O(a⁻⁴ B)` for the corresponding physical two-row upper bound. If the chosen physical convention omits `1/g`, multiply this estimate by `g²`. Fixed-positive-physical-time smoothing does not remove that scaling: replacing lattice differences by physical derivatives restores the respective powers of `1/a`. This source does not supply the physical upper bound M or a strictly positive lower bound b for the preceding Hankel test.

A distinct observable has a signed bound outside the narrower source strip. [Signed thermal pressure §4, (5)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3edefc6c293e92c7f82f6f2c3e5cf6f7b8b33a4a/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md#L47-L68), blob c7f28dfd75174d27d13be2d780053602f75de7f1, uses the original Wilson coupling `β=4/g²≥2` throughout `|m|≤1/2592`. A literal temporal plaquette deficit mark `1−τ` at one kinetic factor is `−∂β exp(−β+βτ)` on that factor alone. Cycling the mark to the positive electric formulation puts the derivative multiplier on the one-link representation projection, with ordinary antiperiodic normalization and no gauge sign replacement:

```
〈1−τ〉β = −E_el[(log λ_d)'(β)]
λ_d(β) = 2 exp(−β) I_d(β)/β, d = 2j+1 ≥ 1.
```

The trivial irrep is `d=1`. Equation (5) bounds the derivative below by `−5/(2β)` and above by `φ((d+1/2)/β)`, with `φ(x)=sqrt(1+x²)−1`. Since `d+1/2≤3d/2` and rationalizing gives `φ(3x)≤9φ(x)`, (6) gives absolute integrability of the multiplier and the two-sided bound:

```
−9 C B/β ≤ 〈1−τ〉β ≤ 5/(2β).
```

At `β=4 log(N)/K, n=N, V=N⁴`, this is `O(1/log N)` on the original signed ordinary trace without the earlier `N⁻⁸ᐟ⁵` restriction. This corrects the restriction of the earlier undamped trace result in this PR. The unbounded relative operator, multiple marks with source-dependent spectral weights, and dimensionful field strengths are not implied. Neither C14 nor any score changes.

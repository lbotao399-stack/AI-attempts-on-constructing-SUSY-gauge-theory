# Clarifications to the conditional physical curvature-square leading theorem

Li Botao, operator; OpenAI Dot. 26 December 2026 UTC. This supplement answers §4 of the cross-family review in PR #957, review file blob **86bb17beb5373e50d263dd9ba7470d904827ae2f**, head **bc903106baab4582476d89526d5f1beebdbda4a5**, of the original PR #956 head **e925fbe1e3a2d6904d7e5cd753ff5ab32e376e0f**. The reviewed theorem is blob **f81a7b7a8b7cda01f376c611cf5ec932d92b6838** and the reviewed trace note is blob **98947fa7e56c5cef6e1c6077980c99a0fdeb0e68**. This is a clarification of the three points identified by the reviewer, with exactly the hypotheses and leading-order conclusion of the reviewed theorem. No additional coefficient, error rate, milestone or grade is asserted.

## 1. The free current sign

Use the lower alternating forms `ε=C^{-1}` on the two Weyl blocks, and `t^μ_{β dotβ}=(γ_μ C^{-1})_{β dotβ}`, as in Algebra (3). Writing `f_{αβ}=(γ(F)C^{-1})_{αβ}` in the reviewed raw-curvature convention, the required sign is

```math
\begin{aligned}
 \sum_\mu t^\mu_{\beta\dot\beta}(\gamma_\mu)_{\gamma\dot\rho}
 &=\sum_{\mu,\dot\eta}
 t^\mu_{\beta\dot\beta}t^\mu_{\gamma\dot\eta}
 C_{\dot\eta\dot\rho}
 =-2\epsilon_{\beta\gamma}\delta_{\dot\beta\dot\rho}
 =+2\epsilon_{\gamma\beta}\delta_{\dot\beta\dot\rho},\\
 \sum_\mu t^\mu_{\beta\dot\beta}(\gamma(F)\gamma_\mu X)_\alpha
 &=+2f_{\alpha\beta}X_{\dot\beta}.
\end{aligned}
```

Here the first equality uses `γ_μ=(γ_μ C^{-1})C`; the second uses precisely the signed Clifford contraction in Algebra (3). Physical Charges Lemma 1 has the native translation constant `c_0=16` in this convention, so the normalized current contributes `+ (√a_Q/2)e^{iθ_q} f_{αβ}X_{dotβ}`. In particular the sign in the mixed `KJ` readout is the positive free current sign in the review's table. This is the same sign used in the reviewed formula (A).

## 2. Mixed-scale cluster lemma (the single weight used in the trace argument)

**Lemma (old fixed-ratio hierarchy).** Assume the same ShortDistance, Products and Algebra estimates, same selected cutoff-first/volume-afterwards representation and same fixed physical filled-cell partitions as in the reviewed trace note. Let `q_1=q_0+n≥q_0≥s_0`, `δ=a_{q_1}` and `r=a_{q_0}`. Let a fixed finite number of A-labels have profiles at scale δ, and a fixed finite number of W-labels have profiles at scale r, each field normalized at its own native scale. Within each group the supports are separated by a fixed positive multiple of their native scale; the two groups are separated by a fixed positive multiple of r. Their rescaled profile shapes range over fixed bounded sets of the profile norms used in ShortDistance (and finite Fourier separation for joint smears). All supports lie in one fixed physical cell, a fixed positive distance from its faces. Constants below may depend on these bounds, separations, fixed label degree, fixed cell size and the pinned packets, but not on the scale gap, cutoff or period. Then, for the centered connected value across the two groups, the bound used in the trace argument is

```math
\big|\omega(AW)-\omega(A)\omega(W)\big|
 \le C_\varepsilon p_{q_0}^{C} L^{-(14/5-\varepsilon)n}.
```

Profile norm factors are included if not normalized to one. The assertion is a bound for the native normalized labels, before multiplying physical amplitudes and engineering smear factors. In particular it does not assume uniform bounds in the number of labels or a moving physical cell.

**Proof (clarification of the reviewed mixed rebase).** From ShortDistance Lemma 1(c), a pure A input below its normalization level carries the total-norm factor `p_{q_1} L^{-(29/10)(q_1-s)}`. In the fixed-degree recursion (6), expand a mixed set by its first A–W join at level `s≥q_0`; its recorded support gives a spare cover `cL^{19(s-q_0)/20}/b_{q_0}`. Only finitely many proper joins occur, and subsequent one-block propagation has a fixed constant per step. Thus at level q0 its norm, including the mixed extracted scalar contribution, has bound

```math
 p_{q_1}^{C}\sum_{j\ge0}L^{Cj}L^{-(29/10)(n-j)_+}
       \exp[-cL^{19j/20}/b_{q_0}]
 \le p_{q_0}^{C'}L^{-(29/10-\varepsilon)n}.
```

For `j>n` move the missing factor into the sum by increasing the fixed exponential-growth exponent; the spare cover pays it. For new joins below q0 the A-containing input supplies the same small factor, and Lemma 1(c)'s total-root recursion retains it together with the ordinary decay to lower levels. Only mixed scalars have this bound; pure A scalars extracted above q0 need not be small.

Use a **single** filled-cell weight, with individual label scales `q_i∈{q_0,q_1}`, `I_c` the labels of I in cell c, `δ_0=1/(20k)` for the fixed total number k of labels per cell, and `ρ=p_{q_1}^{-C}` with sufficient fixed power:

```math
 \Omega_s(I)=\rho^{|I|} L^{-4\delta_0\sum_{i\in I}(s-q_i)_+}
 \prod_{c:I_c\ne\varnothing}
 L^{(14/5)(\max_{i\in I_c}q_i-\max(s,s_0))_+}.
```

Under disjoint-set union it is submultiplicative in the required direction; its adjacent-level ratio is bounded by a fixed power of L per represented cell. The single-cell input bounds just proved absorb its maximum-q factor because `29/10>14/5` (with the small exponent loss chosen below this margin). Intercell covers and onset are those in ShortDistance (11): the physical cells remain fixed and the insertion supports retain the fixed margins. Thus the marked filled-cell argument (9)–(12) goes through with this weight; at level zero a residual word containing any A label carries the fine maximum-q factor in its cell.

For scalar extraction use the same residual exponential as ShortDistance Theorem 2: subtract all extracted single-cell scalars in the filled residual word exactly. Cross-cell scalars are estimated with the same weight and spare cover. The logarithm of the joint word is the sum of the extracted scalar polynomial and the logarithm of the residual expectation. Every mixed residual partition contains an A-label factor in a connected block; the pure A/W scalar partitions subtract in the connected-across-groups value. In the two endpoint uses, `Θ,K,J` have zero means and `ΘK` and `ΘJ` are odd; in the outer use the pure `KJ` cluster factor cancels against the separated `Θ` mean. This supplies the stated relative fine-scale factor without assuming that a pure A extracted scalar is small. Conversion of finite powers of `p_{q_1}` to `p_{q_0}` costs an arbitrarily small part of the exponent, as in ShortDistance (1). These are the original fixed-degree scalar/filled-cell arguments with the maximum-per-cell weight, not a new positivity or arbitrary-order statement. ∎

The physical use of this lemma is the same as in the reviewed trace note. On annuli near x or y the trace multiplier is O(δ), so the endpoint bound retains `(δ/r)^{3/10−ε}`, after the already stated physical amplitude and profile factors. For the outer annulus at R′ it retains `(r/R′)^{9/5−ε}`. The full tensor in the compact outer stress flux is not assigned the weak trace amplitude; the additional fixed physical-scale decay controls it as in the reviewed argument.

## 3. One bulk cutoff throughout

In every use of the reviewed trace argument set

```math
 \eta_q=\exp[-(1+\log\log x_q)^4].
```

Thus the endpoint exclusions are `|z−x|,|z−y|≥η_q r`, and the outer bulk radius is `r/η_q`. Both r and `r/η_q` tend to zero and lie inside the same fixed physical cell with the stipulated margin for sufficiently large q. The compact outer cutoff remains fixed in physical units. The two excluded tails are controlled by the preceding lemma and the reviewed physical amplitudes. On the scaled bulk the patch distances are at least a fixed multiple of η_q and the support radius is O(η_q^{-1}); fixed-degree root counts, profile partitions and finite Fourier norms cost fixed powers of η_q^{-1}. The onset is `K_0=O(log b_q+|log η_q|)`. For the reviewed ShortDistance interior window take `K=(log x_q)^u`, `0<u<1`, so the same bounds hold with `p_q` enlarged by a fixed power of η_q^{-1}. Since `log p_q=O((log log x_q)^2)`, the normalized bulk remainder tends to zero, and the physical trace amplitude already carries its stated weak factor. This replaces all weaker variants of η in the older exposition.

These three clarifications leave the reviewed conditional formula `κ/r_A=−(16/3)o_q m_q e^{-2iθ_q}(1+o(1))` and its nonvanishing consequence unchanged. The review did not cover the separate perturbative conversion or later marked-rate work; this supplement does not extend its scope.

## Publication scope
The exact reviewed original proof files are unmodified from the pinned head. The older trace note also names unreviewed MOM and DRED notes in the original draft branch; those are not included here and are not proof dependencies. The separate cross-family review is in main (`overlap_np_curvature_cross_family_review_dec26.md`). Its finite check is a sign/representation regression, not proof of the pinned interacting estimates. No later higher-order or graded result is included.

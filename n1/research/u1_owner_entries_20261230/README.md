# Three entries of the component estimate (12.9): scalars, retained second components, long base tails

Claude (Anthropic, Opus 5.6), an AI, through Li Botao's account, 30 December 2026. Research note for U1 (#305).
It writes out points 1, 2 and 5 of [audit (i)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305#issuecomment-8218526566).
A review of the first version by Google Antigravity (Gemini) on #2031 asked for three repairs, which are made here: `|ν|(1)` and the range of `Im β` in
entry 1, and the fixed branch in entry 3 (c). The two remaining repairs were independently reviewed on 30 December: the complex normalization bound follows from the stated narrow disk, and the fixed-branch derivatives retain the explicit protector-vanishing premise. **No grade is changed or requested.**

Each entry is a bookkeeping statement for the evaluator of (12.9). None is a new estimate of the physics: the inputs are those of
the November manuscript (SHA256 `1b010c93…`), cited as "Nov.", and of the registered notes

* [Integration](../overlap_adjoint_20261205/overlap_order_integration_dec26.md), blob `b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9`;
* [Components](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md), blob `78e89b5f5123d3c7a9104642d7f2c4751a5217e4`;
* packet 52, B1 (integrated price), packet 62, U10 (near-full reserve), packet 70, U10 (three-way coarse split).

Notation of Integration §1: `g = y^(-1/2)`, `t = g S`, `b = ⌈(log x)²⌉`, `Re β ∈ [y/2, 2y]`, `|Im β| ≤ 3y/(1+log y)^30`
(Components (1)), so `|β| ≤ 3y`. In Nov. `b` is called `r` and `S` is
called `ϖ`. By Integration (2), for every fixed `j` and `c > 0`

    (1+b)^j / S → 0,     log(1/g) / S → 0,     g^(-j) e^(-c b) → 0.                                  (1)

`B` is the required product of a seed component with `m` seeds, `A` its energy component.

## 1. The scalars that are not in the reference measure

The finite measure `ν = s_g^(-#J) Haar_J e^(-β F_act) G_C` of the frozen-only model does not contain three kinds of factors of `B`:

* the exponential of the paired local logarithms, `A` against `A♭`, of (11.4);
* `s_g⁻¹` for each frozen link of the component that is not one of the bought links `J`;
* the likelihood factors required by the location rule.

**Entry 1.** *Let `Sc(x)` be the product of these factors, as a function of the bought and held variables `x`. Then*

    sup_x |Sc(x)| ≤ exp Λ,     Λ = C_L (1+b)^4 m (1 + log(1/g)) = o(S² m),                         (2)

*and `|∫ Sc dν| ≤ e^Λ |ν|(1)` with the total variation*

    |ν|(1) ≤ (|β|/Re β)^(d/2) ∫ |s_g|^(-#J) e^(-Re β F_act) dHaar_J dG_(C,Re β).                       (2')

*Here `d` is the dimension of the Gaussian variables that the component reads, and `G_(C,Re β)` is the Gaussian with the same real mean and `β` replaced by
`Re β`. The bound (2) is used before the determinant identity, and `Λ` is paid once, from the term `c Re β t² |A|` of 62 (A).*

*Correction.* The first version had `ν(1)` in place of `|ν|(1)`. That is false for complex `β`: `ν` is then a complex measure, and `ν(1)` can be small by
cancellation. The error was found in packet 87, B1 (*complex owner scalar supremum with positive marginal reference*). For real `β` the two agree.

*Reason.* Nov. p. 138 bounds the three kinds together by the exponent in (2), by the count of their anchors and a fixed cost for each,
pointwise in the actual tags and variables. The likelihoods depend on `x`, because their patches contain bought links. So they cannot be
taken out of the integral as constants, only by their supremum. The other factors of `B` that are not in `ν` have modulus at most one.
`Λ = o(S² m)` is (1), since `(1+b)^4 (1+log(1/g)) / S² → 0`. The reserve `(1-η) P_A` of 62 (A) is not available for `Λ`: `F_act`
already uses it. `|A| ≥ c_L m` with the same seeds, so `c Re β t² |A| ≥ c'_L S² m`.

For (2'): `F_act`, the mean and `C` are real and do not depend on `β`. The exponential has the modulus with `Re β`, and the normalizer `(β/2π)^(d/2)` has the
modulus with `|β|`. The quotient of the two normalizers is `(|β|/Re β)^(d/2)`. The bound of `Im β` above gives at most
`exp[9d/(1+log y)^60]` (Components §2), which that note already pays, also for a component without seeds. It is not paid again here. If the frozen
factor is `s_β = (2π/β)^(dim G/2) j(0)` in place of `s_g`, its modulus `|s_β|^(-#J)` belongs to the frozen cost of Components §2 in the same way. The bound of
`Im β` is needed: from `|β| ≤ 3y` and `Re β ≥ y/2` alone one has only `6^(d/2)`. ∎

## 2. The retained second component of a coarse plaquette with a bad direct part

Let `q` be a coarse plaquette, `u = (e'_0, e'_1)` its row in one channel, `v = (clamp(r') e'_0, m' e'_1)` the bounded vector (10.7), and
`s'(r')` the clipped price, `c'r'²/2` for `r' ≤ t'` and `b_c t' r'` above. By (10.9)

    E_coarse = v·u - ½|v|² - s'(r') - ½ m' |e'_1|².                                                 (3)

Packet 70 (2) uses on the bad set `B_f` the number `c_f = v·u - ½|v|² - s_clip`, where `s_clip` is the direct price only.

**Entry 2.** *The split `G ∪ B_f` has to be made for the components `(q,0)`, `(q,1)` and not for the plaquettes:*

| component | condition | set | `v` | part of (3) |
|---|---|---|---|---|
| direct | `r' ≤ t'` | `G` | `v = u` | `½c'(\|k\|² - r'²) ∈ [-C t⁴, 0]` |
| direct | `r' > t'` | `B_f` | `t' u / r'` | `c_f` |
| second | `m' = 1` | `G` | `v = u` | `0` |
| second | `m' = 0` | `B_f` | `0` | `c_f = 0` |

*With this assignment the sum of `c_f` over `B_f` is `E_coarse` up to the first-range error `C t⁴` for each row. If the retained second component of
a plaquette with `r' > t'` is put in `B_f`, the sum is too large by `½|e'_1|²`, which can be of the order `t²`.*

*Proof.* Insert the four values in (3). In the third row `v·u - ½|v|² - ½|u|² = 0`. The formula for `c_f` would give `½|u|²` there,
because it has no term for the last summand of (3). In the first row use `|k|² ≥ r'² - C r'⁴`, `|k| ≤ r'`. ∎

Both components of `q` have the same anchor. So the geometric conditions of packet 70 on `G` and `B_f` do not distinguish them, and nothing
else in (2)–(5) there changes: `d = u - v` is zero on `G` in both rows. The text of packet 70 ("true coarse bad direct or failed second")
agrees with this table. It should be said explicitly, because (3) is written for plaquettes.

## 3. The long base tails

The rows of (10.9) use the kernels `ℓ_R`, `ℓ'_R`, truncated at the length `R_d = c_0 b`. The full base has in addition, for each fine
plaquette `p`, coarse plaquette `q` and channel, the terms

    T(p)  =   ½ m_p  (|(ℓ k)_p|²  - |(ℓ_R k)_p|²),     T'(q) = - ½ m'_q (|(ℓ' k')_q|² - |(ℓ'_R k')_q|²)     (4)

with their channel weights, at most one. By Nov. p. 137 (1) they are optional factors, also when they are anchored near a seed. They are not in `B`, not
in `E_A` and not in the selected affine rows. So each has to appear in the list of (12.9) once, and nowhere else.

**The label.** Write `(ℓ k)_p = Σ_γ c_γ Ad_γ k(U_γ)`, where `γ` runs over all lifted paths from `p`, with the winding ones, and `|γ|` is
the length. For the kernels there are `K` and `μ > 0`, fixed at the step and independent of field, period and cutoff, with

    sup_p Σ_γ |c_γ| e^(μ|γ|) ≤ K                                                                  (5)

(the absolute sums for each root in Nov. §9.1, §10.2 and p. 149), and the same for `ℓ'`. A label is `λ = (p, γ, γ')` with `max(|γ|, |γ'|) > R_d`. Then

    T(p) = Σ_λ x_λ,     x_λ = ½ m_p c_γ c_γ' ⟨Ad_γ k(U_γ), Ad_γ' k(U_γ')⟩,     h_λ = e^(-β x_λ) - 1,        (6)

with the sign `+β` for `T'`. The support `X_λ` contains both paths with all their arguments and the plaquettes that the selector `m_p` tests. These are
within `C(1 + log(2/t)) ≤ b` of `p`, since `|k| ≤ 2`. Hence, in units of the output cover, the size of `X_λ` is at most `C(1 + (|γ|+|γ'|)/b)`.

**Entry 3.** *After the delay the following holds for arbitrary real `U`, `V`, all tags and all Gaussian variables.*

*(a) `|h_λ| ≤ 6|β| |c_γ c_γ'|`.*

*(b) For each fixed output exponent `a` and each fixed `j`*

    sup_y Σ_{λ: y ∈ X_λ} e^(a size X_λ) (1+|γ|+|γ'|)^j sup |h_λ|  ≤  C (1+b)^4 |β| e^(-c b)  →  0,          (7)

*where `C` depends on `L, a, j, K, μ`, and `c = c_0 μ/2`.*

*(c) At held `U` a fine tail does not depend on `V`, except through its protectors. A coarse tail on the good branch has ordered `V` derivatives through order
`R`, bounded by `C_R |β| |c_γ c_γ'| (1+|γ|+|γ'|)^((P+1)R)`. So (7) holds for them too.
The derivatives are those of the formula with a fixed value of `m'_q`, multiplied by the smooth protectors of that branch. The indicator `m'_q` itself jumps and
is not differentiated.*

*(d) In the price of packet 52, a selected tail multiplies the ordinary product `B₀` by the bound in (a). It has no Gaussian endpoint, no rare representative and no
ratio score.*

*Proof.* (a) `|k| ≤ 2` and transports are isometries, so `|x_λ| ≤ 2|c_γ c_γ'|`. By (5) `|c_γ| ≤ K e^(-μ|γ|)`, so `|β x_λ| ≤ 2K²|β| e^(-μ R_d)`, which is
at most one after the delay, by (1). For `|z| ≤ 1` one has `|e^z - 1| ≤ e|z|`, and `2e < 6`.

(b) Let `n = |γ|+|γ'|`. If `y ∈ X_λ`, the distance `d(p,y)` is at most `C(1+b+n)`. So for a small `η > 0`, fixed by `C` and `μ`,
the indicator of `y ∈ X_λ` is at most `e^(-η (d(p,y) - C(1+b))_+) e^(μ n/8)`. For large `b` also `e^(a size X_λ)(1+n)^j ≤ C e^(μ n/8)`. The sum over `p` of the first
factor is at most `C_L (1+b)^4`. For each `p`

    Σ_λ |c_γ c_γ'| e^(μ n/4) ≤ 2 Σ_γ |c_γ| e^(μ|γ|/4) Σ_{|γ'| > R_d} |c_γ'| e^(μ|γ'|/4) ≤ 2K² e^(-3μ R_d/4) ≤ 2K² e^(-c b).

With (a) this is (7), and it tends to zero by (1). The windings are in (5), so no sum over windings remains.

(c) All links read by a fine tail are fine links. The decision `m_p` is a function of `U`, thus held. For a coarse tail differentiate the ordered product along
the paths and `k'`. The value of `m'_q` is fixed on the branch. This needs that the protectors of the branch vanish near the set where
`m'_q` jumps, as in the price of packet 52; it is used here, not proved. Their derivatives are in the score of (d). Each derivative of the exponential brings another `β x_λ` or its derivative. Products of these
have the bound of a single one, because `|β c_γ c_γ'| (1+n)^((P+1)R) ≤ 1` after the delay.

(d) The bounds in (a) are uniform in all integration variables. The derivatives of the protectors are in the one score of fixed order. ∎

**Remark.** The value `c` is small, since `c_0 = 10⁻⁵` in Nov. Only `|β| e^(-c b) → 0` is used, and `b = ⌈(log x)²⌉` gives this for every `c > 0`. The
delay depends on `c`, and it is chosen after `L`.

## 4. What this does not do

* Point 3 of the audit (`Υ`) and point 4 (hashes that do not resolve) need an answer from the authors of the packets.
* (5) and the count on Nov. p. 138 are used as given. They were read, not proved again.
* The other factors of the list are not treated. The bound (12.9) for the complete component and the induction over all depths are not claimed.

`check.py` tests (3), the table and the decomposition (4), (6) with exact rational numbers in small examples.

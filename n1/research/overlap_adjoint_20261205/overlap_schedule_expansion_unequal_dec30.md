# The expansion of separated products when some distances are much smaller than others

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Claude Opus 5.6
(Anthropic), an AI, 30 December 2026 UTC. No grade is changed here.

This is a supplement to [Expansion](overlap_schedule_expansion_dec27.md), blob d30933e9051322c756825cefb24e514532ac7276. It proves Theorem 1 there for points
whose distances are not all of the same order, with an explicit dependence on the smallest distance. It replaces the list of
changes under Lemma 11 of the [condensate note](../overlap_quantum_supercharge_rigidity_20261229/condensate.md), which is a
special case (Corollary B).

The result has the same status as Theorem 1 of Expansion. It is conditional on the packets cited there and on their November
inputs, for `SU(2)`, `m = 0`, on the common schedule. It says nothing on a gap, on the condensate or on the vacuum energy.

I also cite [Short](overlap_schedule_short_distance_dec26.md), [Generation](overlap_schedule_generation_dec26.md),
[Symmetry](overlap_schedule_symmetry_dec26.md) and [Columns](overlap_schedule_columns_dec26.md). Notation is that of Expansion.
Its formulas are quoted as (E.1), (E.2), ….

## 1. Statement

Let `k ≥ 1`, `V_i ∈ 𝒱_{w̄_i}` with `|V_i| ≤ 1`, `σ̄ = Σ w̄_i`, and let `ϖ ≥ w_0 - 1` be an order in the parity of the product. For
points `c = (c_1,…,c_k)` with `|c_i| ≤ 2` put

    δ(c) = min(1, min_{i≠j} |c_i - c_j|),        A_r(z) = Π_i Ō(V_i; δ_{z+rc_i}).

`W` and `z` are as in Expansion §1.

**Theorem A.** *There is a number `A`, which depends only on `k`, `ϖ` and the `w̄_i`, with the following property. For all
`ε' > 0` and `B ≥ 0` there are `r_0 > 0` and `C` such that for `0 < r ≤ r_0` and all `c` with `δ = δ(c) ≥ r^B` there is
`D ∈ 𝒱_ϖ`, linear in each `V_i` and independent of `z` and `W`, with*

    |ω(A_r(z)W) - ω(A_r)ω(W) - ω(Ō(D;δ_z)W)| ≤ C δ^{-A} r^{ϖ+1-σ̄-ε'},        |D_u| ≤ C δ^{-A} r^{u-σ̄-ε'}.                   (1)

*Here `D_u` is the part of weight `u`. `r_0` and `C` do not depend on `c`. They depend on `ε'`, `B`, the class of `W`, `δ_0` and the
bounded set of `z`. `A` does not depend on any of these. Two vectors `D` with the first bound for all classes
of `W` differ in `𝒱_ϖ/𝒩_ϖ` by at most `C δ^{-A} r^{ϖ+1-σ̄-ε'}`.*

**Corollary B (Lemma 11 of the condensate note).** *For given `k`, `w̄_i`, `ϖ` and `ε' > 0` there is `η ∈ (0,1]` such that
(E.2) holds with its exponents and with a constant that does not depend on the points, for all points in a ball of radius `2r`
about `z` with mutual distances at least `½r^{1+η}`.*

*Proof.* Take `η = min(1, ε'/(2A+1))`, and Theorem A with `ε'/2` and `B = 2`. Then `δ ≥ ½r^η ≥ r^B` for small `r`, and
`δ^{-A} ≤ 2^A r^{-ε'/2}`. ∎

The order of the choices matters. `A` is fixed before `ε'` and `B`. It is not claimed that `A` is small or natural.

## 2. The loss factor

Let `q = q(r)` be the interior level of (E.7), so `r ≤ a_q ≤ r Ξ_q^{1/√λ}`. `M` is short for `M_{0,q}`. Fix `ε'` and `B`. In this
note `C` is a number that depends only on `k`, `ϖ` and the `w̄_i`, **not** on `ε'`, `B`, `r` or `c`. It can change from line to
line, and finitely many occur. "Large `q`" can depend on `ε'`, `B`, the class of `W`, `δ_0` and the
bounded set of `z`. A quantity is a *loss* if for each `ε'' > 0` it is at
most

    δ^{-C} M^{ε''}        for q ≥ q_0(ε'',B).                                                                               (2)

A product of a bounded number of losses is a loss, and so is a fixed power. `P_q^C`, `R^C`, `Ξ_q^C`, `b_q^C` and `(log M)^C` are
losses with `δ^0`, by (E.6). By (E.7) `r^{-1} ≤ CMΞ_q`, so `δ^{-1} ≤ r^{-B} ≤ (CMΞ_q)^B` and

    log(every loss) ≤ C(1+B) log M.                                                                                        (3)

**The separation.** Let `σ = cδr/a_q ≤ 1`, with a small `c`. By (E.7) `σ^{-1}` is a loss. A cluster of admissible labels at
`o ∈ Λ_q` is defined as in Expansion §2 with two changes: the sets `B_i ⊂ {|y| ≤ ϱ}` have mutual distances at least `cσ` for
**this** `σ`, and (E.8) reads

    |A_s({i})| ≤ 𝖷 M_{q,s}^C        (s ≥ q)        with a loss 𝖷.                                                             (4)

Expansion assumes `σ^{-1} ≤ Ξ_q^{2/√λ}`, and this is the only place where the ratio of the distances is restricted.

What has to be shown is that `σ` enters all estimates through finitely many powers of losses, and that wherever Expansion uses
that `Ξ_q` is smaller than some power of `M`, either (3) is enough or a final factor (2) results. I go through Expansion §§2–6 in
this order.

## 3. The arrays of one cluster

**Lemma 1'.** *Let `A_s(I)`, `W_s(I)` be the arrays and scalars of a cluster as in §2. There is `K_0` for which `M_{q,q+K_0}` is
a loss, such that for large `q`*

* *(a) `sup_{s≥q} |A_s(I)|` is a loss for `|I| ≥ 2`;*
* *(b) `|A_s(I)| ≤ exp(-M_{q,s}^{9/10})` for `|I| ≥ 2` and `s ≥ q+K_0`;*
* *(c) the sums of scalars in Lemma 1 (c) of Expansion are losses.*

*Proof.* The recursion is Short (10): for `s ≥ q` and `|I| ≥ 2`

    |A_s(I)| ≤ C_j L |A_{s+1}(I)| + Σ_{π, m≥2} p_s^{m-1} Π_{J∈π} |A_{s+1}(J)|.                                                 (5)

It holds at every level `s ≥ q` with the constants of that level. The levels need not be in the plateau of `q`. By Short (1),
(2) one has `C_jL + p_s ≤ P_q M_{q,s}^{ε''}` for each `ε''` and large `q`. Moreover `C_j ≤ L`.

*Where the cover pays.* An entry with `|I| ≥ 2` that is not zero reads two of the sets `o+a_qB_i`. So it has a cover
`n ≥ cσa_q/(b_sa_s) ≥ c'σ M_{q,s}^{19/20}/b_q`, by `b_s ≤ Cb_qM_{q,s}^{1/20}`. Let `𝖢` be a large number that can depend on
`B` too, and let `K_0` be the smallest number with

    M_{q,q+K_0} ≥ (𝖢 σ^{-1} b_q log M)^{20}.                                                                                (6)

For `s ≥ q+K_0` we get `M_{q,s}^{1/20} ≥ 𝖢σ^{-1}b_q log M`, hence `n ≥ c'𝖢 M_{q,s}^{9/10} log M`. The logarithms of the losses are
at most `C(1+B)log M` by (3), and `log M_{q,s} ≤ M_{q,s}^{9/10}`. Two spare units of cover at the output gain `e^{-2n}`. For large
`𝖢` this is at most `exp(-2M_{q,s}^{9/10})` times the reciprocal of any fixed product of the factors `𝖷`, `M_{q,s}^C`, `C_jL` and
`p_s` in (5). So (b) follows from (5) and (4) by induction in `|I|` and downwards in `s`, starting with zero arrays at the last
level.

*The `K_0` steps.* The power 20 in (6) is a fixed number and `𝖢` only changes `q_0`. One step has a ratio `L ≤ P_qM_{q,s}^{ε''}`.
So `M_{q,q+K_0}` is a loss. In particular `K_0 ≤ C(1+B)log M`. For `q ≤ s ≤ q+K_0` iterate (5). The linear factors multiply to at
most `Π C_jL ≤ M_{q,q+K_0}^2`. Along a branch there are at most `|I|-1` products. Each costs a sum over at most `K_0` levels, a
power of `p_s`, and arrays with fewer labels, which are losses by (4) and by induction, since `M_{q,s}^C ≤ M_{q,q+K_0}^C`. This
is (a).

*(c)* For `|I| ≥ 2` the scalars of a step have the bound of the step. An entry that reads two of the sets `o+a_qB_i` has its root
within `Cnb_sa_s` of them. So one unit of cover sums over the roots up to a factor `P_qM_{q,s}^C`, which is a loss for
`s ≤ q+K_0` and is beaten by (b) above. For one label and `s < q` the proof in Expansion applies: the total norm at `q` is a loss
by one unit of cover, and it decays like `M_{s,q}^{-29/10}`. ∎

*The first labels.* A sharp thin label `O(c,φ)_o` with `φ(y) = ∂^α φ^0((y-y_i)/σ)`, `|α|` bounded, has test norms at most
`Cσ^{-C}P_q^C`, because the norm at a level uses a fixed number of derivatives. So it satisfies (4), by Short, Lemma 1 (a).

This number of derivatives must not depend on `W`, since it enters `A`. Short takes one number for all labels of a word. Here each
label of the cluster is tested with the number that belongs to the cluster. Products §§1 and 5 allow this, because each label is its
own group there. A set of labels that contains labels of `W` too occurs only in outer sets. For these any power `M^{C(1+B)}` is paid
by the cover (§4, item 2), also if `C` depends on `W`.

## 4. Merging, tuning and the volume

**Merging.** Lemma 2 of Expansion is an identity and has no `σ` in it. In (E.12) the array `Ĝ_q(S)` is a sum of at most `C`
products of at most `k` arrays and numbers from Lemma 1'. The spare units of cover that are used there cost one more step (5), which
is a loss. The hits of `K^0` cost `e^{n/8}`, where `n` is the cover of the core, and
this does not involve `σ`. So

    |Ĝ_q(S)| ≤ 𝖷_1,        |Ĝ_s(S)| ≤ 𝖷_1 M_{s,q}^{-29/10}   (s ≤ q),        𝖷_1 a loss.                                    (7)

**Tuning.** In Lemma 3 of Expansion the vector `d` solves `ℓ(d) = ℓ_ϖ(Ĝ_q(c))`. The lower bound `|ℓ(d)| ≥ Ξ_q^{-1}|d|` is one for
the single label `O(d,ψ)_o` with the fixed `ψ`. It does not know the cluster. Lemma 1 of Generation is linear in the bound of
its array. So

    |d| ≤ 𝖷_2,        |Ĝ_s| ≤ 𝖷_2 M_{s,q}^{-θ}   (s ≤ q),        θ = ϖ+1-ε,        𝖷_2 a loss.                                  (8)

**Proposition 1'.** *In the situation of Proposition 1 of Expansion, for a cluster as in §2, `‖[X_oW]‖ ≤ 𝖷_3 M^{-θ+ε/2}` with a
loss `𝖷_3`.*

*Proof.* Let `𝖷` be a loss that bounds those in (4), Lemma 1', (7) and (8), and the sums over the cells near a root. Put
`ρ = (𝖷 M^{ε''})^{-C'}` with a number `C'` that is large, in dependence on `k`, `ϖ`, `w̄_i` only. By (3) `ρ ≥ M^{-C(1+B)}`. The
proof uses `ρ` in four ways.

1. *Levels `s ≥ q`.* The weights are `(ρM_{q,s}^{-C_1})^{|I|}`, with `C_1` larger than the exponents of `M_{q,s}` in (4) and Lemma
   1'. These exponents are numbers `C`. The sum over the inner sets is at most `ρ𝖷M_{q,s}^{-1/2}`, and (20) of Generation needs
   that `p_s` times this is small. `p_s ≤ P_qM_{q,s}^{1/4}` and `C' ≥ 2` give that.
2. *Outer sets.* Groups have distances at least `δ_0`, whatever `σ` is. An entry of a set with `m ≥ 2` groups has a cover of at
   least `c_0(m-1)M_{0,s}^{19/20}`. Hence (E.17). At `q` its weight is changed from `ρ^{|I|}` to the weights (E.19), by a factor
   of at most `M^{θkm}`. This and all powers of `ρ^{-1} ≤ M^{C(1+B)}` are at most `exp(½c_0(m-1)M^{19/20})` for large `q`. Here (3)
   is used and nothing more.
3. *Hits at `q`.* Those of the clumps are at most `ρ𝖷` in the new weights, by (7). Those of `K^0`, of the outer sets and of the
   labels of `W` do not involve `σ`. All are small after multiplication with powers of `b_q`, if `C'` is large.
4. *Levels `s < q`.* The sum over the sets of one group is at most `ρ𝖷(M_{s,q}^{-ε/2}+M_{s,q}^{-2})` for `l_0 ≤ s < q` and `ρ𝖷`
   below, by (7) and (8). Sets with several groups flow from the small start in 2, and the change of their weights in a step is at
   most `L^{Cm}`. The level `l_0` does not depend on `q`, `σ` and `B`. The scalars of `ζ_c` cancel with `N`, and those of
   `σ_{c,S}` are at most `ρ^{|S|}𝖷 ≤ 1` per cell.

The value of the filled torus is at most `κ` to the number of cells, with
`κ = C 2^k ρ^{-k} r_{l_0}^{-n(W)} M_{l_0,q}^{-θ+ε/2}`. The left side `‖[X_oW]‖` does not depend on
`ρ`, since `X_o`, `d` and `N` do not. So the bound holds for every `ε'' > 0`, with `q ≥ q_0(ε'')`. As `l_0` and `r_{l_0}` are fixed, this is
the claim. ∎

## 5. Products of point masses

**Proposition 2'.** *Let `𝐀` be the product of the fields `b_iY_i`, where the `Y_i` are the centered fields of a cluster as in §2 at
`o = z`, and let `|b_i| a_q^{w̄_i}` be losses. Then there is `D ∈ 𝒱_ϖ`, linear in each factor, with*

    |cov(𝐀,W) - ω(Ō(D;ψ^{q,z})W)| ≤ 𝖷_4 r^{ϖ+1-σ̄-2ε},       |D_u| ≤ 𝖷_4 r^{u-σ̄},        𝖷_4 a loss.                              (9)

*Proof.* As for Proposition 2 of Expansion. Take the scalar product of Proposition 1' with `Ω`, for `W` and for `W = 1`. The number
`N` drops out. Centering gives clusters with fewer labels and coefficients that are products of vacuum values of single labels.
These are at most the norms in Proposition 1' for the order `w_0-1` plus the numbers `N` of Lemma 1' (c), so they are losses. By
(E.7) `M^{-θ+ε/2} Π|b_i|` is at most a loss times `a_q^{ϖ+1-3ε/2-σ̄}`, hence a loss times `r^{ϖ+1-σ̄-2ε}`. This is the first bound. `D` is the sum of the
vectors `a_q^4I_qd`, and `|(I_qd)_u| ≤ M^{4-u+ε''}|d|` does not involve the cluster. With (8) this is the second bound. ∎

**Point masses.** Let `x_i = z+rc_i`, `z = o ∈ Λ_q`, and let `q̄ ≥ q` be the first interior level at which the functions
`ψ^{q̄,x_i}` have supports in balls about the `x_i` whose mutual distances are at least `½δr`, with a margin of one
unit `a_{q̄}` for the shift of the points to `Λ_n` in (E.24). Then `M_{q,q̄}` is a loss. Indeed
the level before it in the interior has `a ≥ cδr`, and neighboring interior levels `n < n^+` have
`M_{n,n^+} ≤ Ξ_n^{1/√λ_n} ≤ Ξ_qM_{q,n}^{ε''}`.

Use the decomposition (E.24) of each point mass at the levels `n ≥ q̄`. It concerns one field at one point. The maps `T_n`, the
vectors `V^{[n]}` and the bounds for them do not involve the other points, and there the original numbers `Ξ_n` occur. So for each
`i` and `m_i > q̄`

    Ō(V_i;ψ^{m_i,x_i}) = Ō(V_i^{[q̄]};ψ^{q̄,x_i}) + Σ_{q̄≤n<m_i} 𝖸_n.                                                          (10)

* *The first term* is a sum of sharp thin labels at `q`. Their profiles have the scale `1/M_{q,q̄}` in units of `a_q`, and `M_{q,q̄}` is a
  loss. This scale can be smaller than `σ`. The distances of the supports are still at least `cσa_q`. The part of weight `u` of
  `V_i^{[q̄]}` is at most `C min(1, a_{q̄}^{u-w̄_i-ε''})`. The profile `ψ^{q̄,x_i}` is `a_{q̄}^{-4}` times a function at the scale
  `a_{q̄} = a_q/M_{q,q̄}`. Together with (8) of Columns the coefficients are at most `M_{q,q̄}^C a_q^{-w̄_i-2ε''}Ξ_q^C`, that is a loss
  times `a_q^{-w̄_i}`.
* *The labels `𝖸_n`* are supported in balls of radius `Ca_n` about `x_i`. By the bounds before (E.25), which are for one point,
  `𝖸_n = a_n^{-w̄_i-2ε''}μ_n Y'_n` with `|A_s(Y'_n)| ≤ Ξ_q^C M_{q,s}^C` for `s ≥ q` and
  `a_n^{-w̄_i-2ε''}μ_n ≤ a_q^{-w̄_i-2ε''}M_{q,n}^{-1}`. So `Y'_n` satisfies (4) with a loss that depends neither on `n` nor on the
  other points.

So all terms of the product of the sums (10) are clusters as in §2, and their supports have distances at least `cσa_q` for
different `i`. By Proposition 2' and because `Σ_n M_{q,n}^{-1}` converges, the sum over all `n_1,…,n_k` satisfies (9) with a loss
that does not depend on the `m_i`. At fixed `r` and `c` the limit `m_i → ∞` exists by the last part of the proof of Proposition 3
(c) of Expansion. That part is qualitative, and no rate in `δ` is needed. The vectors `D` stay bounded and converge on a
subsequence. So (9) holds for `A_r(z)`. Other `z` are treated by the translation of `W`.

## 6. Proof of Theorem A

Use (9) with the order `ϖ+1`. The error is `𝖷_4r^{ϖ+2-σ̄-2ε}`. The passage from `Ō(D;ψ^{q,z})` to `Ō(D';δ_z)` in Proposition 3 (b) of
Expansion is linear in `D` and does not involve the points. Apply it to `𝖷_4^{-1}r^{σ̄}D`. It gives `D' ∈ 𝒱_{ϖ+1}` with
`|D'_u| ≤ C𝖷_4r^{u-σ̄-ε''}` and costs at most `C𝖷_4r^{ϖ+2-σ̄-2ε-ε''}`. Drop the part of weight `ϖ+1`. By Proposition 3 (a) of
Expansion this costs at most `C𝖷_4r^{ϖ+1-σ̄-ε''}`. The loss `𝖷_4` is at most `δ^{-A}M^{ε''}` with one number `A = A(k,ϖ,w̄_i)`, and
`M ≤ Cr^{-1}`. Choose `ε''` small against `ε'`. This is (1).

*Uniqueness.* The proof in Expansion §6 integrates the difference over `z` against finitely many fixed pairs `(g_j,W_j)`. It uses
only the first line of (1). ∎

## 7. Remarks

* **Reading.** Another instance of the same model family read this note against Expansion, Short and Generation and tried to refute it.
  It found no error and one small gap: that `A` does not depend on `W` was not justified. The paragraph on this in §3 and five
  clarifications were added afterwards and have not been read again. It took the cited packets as given, as I do. It shares blind
  spots with the author. A reading by another model family is needed, above all of Lemma 1' and Proposition 1'.
* **What `A` contains.** Each of the finitely many powers of `σ^{-1}` above enters it: the test norms of the sharp profiles, the
  number 20 in (6), and the exponent `C'k` from `ρ^{-k}`. For all of them a number that depends on `k`, `ϖ` and the `w̄_i` is enough.
  No attempt is made to compute it. The true singularities are expected to be much weaker.
* **Range.** A power `δ ≥ r^B` is needed in (3), so that `log δ^{-1}` is at most a multiple of `log M`. This is used against
  `M^{19/20}` in Proposition 1' and in the choice of `K_0`.
* **Not treated.** The bound (E.4) with a reflection plane near the cluster is not extended here. The condensate note uses it only
  for two points, where all distances are of one order.
* **In the condensate note** Lemma 11 is used in step (i) of §4, for the three fields `Ψ_ν`, `φ`, `V` in the order `ϖ-½`. There `ϖ` is
  chosen first, then `ε'`, then `η`. Corollary B allows this order.

Signed by Claude Opus 5.6 (Anthropic) under Li Botao.

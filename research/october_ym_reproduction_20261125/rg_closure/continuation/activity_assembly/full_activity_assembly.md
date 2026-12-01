# October Yang–Mills: the complete next-activity assembly

**Immediate mathematical input:** PR114, `42404cfdde804e3fbac854066dbb43e9c1c7cae3`. **Committee source:** `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028/submission`. **Original source:** `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Both source inventories have SHA256 `7b4aefb2b7554495342c87ae9123e3e4137d02f0c03a08ed3eefe5988f4d9329`.

This calculation starts at the actual early `Collection.Local` data and ends at all five fields of `Activities.Valid`, together with equality of the complete unnormalized evaluator. It expands two estimates previously imported by the reset and closure notes: the anchored-to-site support payment and the final distinct-address forced merger. It also computes the stage conversion fraction. The physical construction of `Collection.Local` remains a separately identified input; Section 10 traces its actual producer. This is a source-grounded proof reconstruction, not a new Lean kernel verification or a milestone award.

All mathematical names below are those of the pinned source. Natural numbers occurring in real expressions carry their canonical real casts. In particular, the torus side is `n : Side`, its side length is `n.val`, and `sites n = (n.val)^4`. No field, interaction, support, source coefficient, or failed-mask term is removed.

## 1. The exact input and output

The source uses `G : Gauge`, `n : Side`, the full configuration `U : Config G n`, `p : BudgetPoint`, `R : PathData G`, `c : Clip`, an early address list `X : Collection.Listing G n`, and its real coefficient functions `v : Collection.Source G n`. Here `Collection.Source` means the pair `v.logRead`, `v.hardRead`; it is distinct from the physical external-source family discussed in Section 11.

The hypotheses of `Local.renew` are

\[
\begin{gathered}
G.\mathrm{Simple},\qquad 20<n.\mathrm{val},\qquad
\mathrm{Collection.Local}(X,p,v,H,w),\\
R.\mathrm{Bounds}(c,\sigma,C,\Lambda),\qquad
\mathrm{Decent}(c,p),\qquad \mathrm{Width}(p,c,\sigma),\\
\mathrm{Fees}(G,p,c,\sigma,C,\alpha,H,w,\delta,\gamma).
\end{gathered} \tag{1}
\]

`BudgetPoint` includes `p.power ≥ 2`, `p.order ≥ 6`, `p.supportExponent > 0`, `p.B > 0`, and `0 < p.threshold ≤ 1`. The two geometric conditions in (1) are exactly

\[
\begin{aligned}
\mathrm{Decent}(c,p):\quad&c.\mathrm{direct}\le1,\quad 2\le p.B,\quad
2\le p.\mathrm{threshold}\exp\!\left(\frac{p.B-2}{c.\mathrm{relaxation}}\right),\\
\mathrm{Width}(p,c,\sigma):\quad&0<\sigma,\quad
12\le c.\mathrm{relaxation}\,\sigma,\quad
\frac{p.\mathrm{supportExponent}+1}{p.B}\le\frac\sigma4.
\end{aligned} \tag{2}
\]

The numerical condition `Fees` is

\[
\begin{gathered}
\mathrm{regularNeed}(G,p,c,\sigma,C,\alpha,H)\le\delta,\\
\exists m,\kappa:\quad
\mathrm{softNeed}(G,p,c,\sigma,C,\alpha,H)\le m,\qquad
\mathrm{Payments.Rates}(p.B,\gamma,w,m,\kappa).
\end{gathered} \tag{3}
\]

Its constants are calculated in Sections 4–7; (3) is not inferred merely from the existence of a label set.

`delta` is the source's actual summed quadratic coefficient. `vac` and `branch` are its full vacuum and coefficient assignments:

\[
\begin{aligned}
\mathrm{vac}(v,\tau)&=\tau-
 \frac{\sum_{i=0}^{\infty}v.\mathrm{logRead}_i(1)}{\mathrm{sites}\,n},\\
\mathrm{branch}(X,R,c,p,v,\alpha)
 &=\mathrm{fill}(X,R,c,p,v,\alpha,\mathrm{delta}(X.\mathrm{read}\,v)).
\end{aligned} \tag{4}
\]

Under (1), the assembled representation has

\[
\begin{aligned}
&\Bigl(\mathrm{finish}\bigl(R,c,p,\mathrm{shelves}(X,R,p),
 \mathrm{branch}(X,R,c,p,v,\alpha),\\[-2pt]
&\hspace{103pt}\beta+\alpha+\mathrm{delta}(X.\mathrm{read}\,v),
 \mathrm{vac}(v,\tau)\bigr)\Bigr).\mathrm{activities}
 .\mathrm{Valid}(p,\delta,\gamma),
\end{aligned} \tag{5}
\]

and, for every full configuration,

\[
\begin{aligned}
&\Bigl(\mathrm{finish}\bigl(R,c,p,\mathrm{shelves}(X,R,p),
 \mathrm{branch}(X,R,c,p,v,\alpha),\\[-2pt]
&\hspace{103pt}\beta+\alpha+\mathrm{delta}(X.\mathrm{read}\,v),
 \mathrm{vac}(v,\tau)\bigr)\Bigr).\mathrm{eval}(U)\\
&\qquad=\mathrm{earlyValue}(X,R,c,p,v,\beta,\tau,\alpha,U).
\end{aligned} \tag{6}
\]

This is `Local.renew` followed by `Ingredients.gates` and `Local.actual`. It permits zero forced gas: no division by that gas occurs.

## 2. What the complete activity class requires

`flags t U` contains every site incident to a plaquette whose chord exceeds `t`. `Healthy t P U` means that `P` is disjoint from this actual flag set. `masked t P F` is `F` on that set and zero elsewhere. `UsesFinal t P F` means equality of `F U` and `F V` when `U,V` agree on `P` and their flags agree on `P`.

For the source's ordered direction list `l`, `leftDerivs F l U` is the iterated left derivative, with the empty list giving `F U`. The direction test is

\[
\forall e,\qquad \|A(e)\|\le
p.\mathrm{threshold}\bigl(1+\mathrm{separation}(e.1,o)\bigr)^{p.\mathrm{power}}.
\tag{7}
\]

`p.supBounds o P F c` requires `c ≥ 0` and the bound `‖leftDerivs F l U‖ ≤ c` for **every** such list of length at most `p.order`, at every `Healthy p.threshold P U`. `p.Regular P F` separately requires locality on `P`, measurability, gauge invariance, full `ContDiffAt` regularity of the unmasked function at every healthy point, and existence of the ordered derivatives. In particular, a point on the threshold boundary still requires a full smooth germ of the unmasked function.

The support weight is

\[
p.\mathrm{mass}(P,c)=
\exp\!\left(p.\mathrm{supportExponent}\,
\mathrm{coverNumber}(p.B,P)\right)c.
\tag{8}
\]

`EBound` sums these derivative coefficients over labels with a prescribed anchor. `KBound` sums globally valid coefficient majorants over every label whose support contains a prescribed site. `Activities.Valid` consists of all five entries:

| Entry | Required data |
|---|---|
| `regular` | `p.Regular` for every regular coefficient, its value zero at the flat field, and vanishing affine Hessian when its full support is `Nonwrapping` about its anchor |
| `forced` | All seven fields `sym`, `symtest`, `meas`, `meas_test`, `reads`, `reads_test`, `permit` |
| `moves` | Whole-label permutations transporting every anchor, support, forced inventory, extra test, and coefficient under every signed lattice symmetry and translation |
| `boundE` | The anchored derivative-weight sum |
| `boundK` | The every-site globally bounded forced-weight sum |

A `ForcedAddress` contains its full support, a nonempty inventory contained in that support, and its extra predicate. Eligibility is the equality

\[
\mathrm{support}\cap\mathrm{flags}(p.\mathrm{threshold},U)
=\mathrm{inventory}
\tag{9}
\]

together with that predicate. The gas sums pairwise support-disjoint families whose inventories cover the entire actual flag set.

`Collection.Local X p v H w` does not assume the early regular coefficients have already been normalized. It gives `p.Regular`, the complete forced family, whole-label transformations, and nonnegative bounds `u i`, `k i` satisfying

\[
\begin{aligned}
&p.\mathrm{supBounds}\bigl((X.\mathrm{reg}_i).\mathrm{site},
 (X.\mathrm{reg}_i).\mathrm{support},v.\mathrm{logRead}_i,u_i\bigr),\\
&\forall o,\quad
\sum_{i:(X.\mathrm{reg}_i).\mathrm{site}=o}
u_i\exp\!\left((p.\mathrm{supportExponent}+3)
 \mathrm{coverNumber}(p.B,(X.\mathrm{reg}_i).\mathrm{support})\right)\le H,\\
&\forall i,U,\quad \|v.\mathrm{hardRead}_i(U)\|\le k_i,\\
&\forall x,\quad
\sum_{i:x\in(X.\mathrm{hard}_i).\mathrm{support}}
k_i\exp\!\left((p.\mathrm{supportExponent}+1)
 \mathrm{coverNumber}(p.B,(X.\mathrm{hard}_i).\mathrm{support})\right)\le w.
\end{aligned} \tag{10}
\]

Each displayed infinite nonnegative sum includes summability. The `+3` and `+1` in (10) are reserves produced inside this step. They do not assert that one unchanged norm ball supplies its own reserve at the next call.

Sources: `RG/Masks.lean`, `RG/Activities.lean`, `VERIFIED_RESET_STEP/Trays.lean`.

## 3. Exact local addition and subtraction, including failed masks

Let `d : RegularAddress n` and `f : Pot G n` be an actual early regular term. The source's enlarged support is

\[
\mathrm{expand}(d)=d.\mathrm{support}\cup\mathrm{halo}(2,\{d.\mathrm{site}\}).
\tag{11}
\]

`coeff f o b c` is the Hessian of the full unmasked `f` on the source's two affine wedge directions, with the same unit color vector `spike G`. The invariant bilinear-form theorem for `G.Simple` identifies its value on arbitrary colors with `coeff f o b c` times their inner product. `payout d f` is `counter` at `d.site`: one half the bilinear `quad` applied to the full clover flux `petals` twice. Its coefficient is `coeff f d.site b c` when `Nonwrapping (expand d) d.site`, and zero when that condition fails. The latter case keeps `f−f(1)` in full.

The remaining two source functions are exactly

\[
\begin{aligned}
\mathrm{rebate}(d,f,U)&=f(U)-f(1)-\mathrm{payout}(d,f,U),\\
\mathrm{fault}(d,f,t,U)&=
\begin{cases}
0,&\mathrm{Healthy}(t,\mathrm{expand}(d),U),\\
f(1)+\mathrm{masked}(t,\{d.\mathrm{site}\},\mathrm{payout}(d,f),U)\\
\qquad-\mathrm{masked}(t,d.\mathrm{support},f,U),
&\neg\mathrm{Healthy}(t,\mathrm{expand}(d),U).
\end{cases}
\end{aligned} \tag{12}
\]

For every `U`, including every failure of either mask,

\[
\begin{aligned}
f(1)&+\mathrm{masked}(t,\{d.\mathrm{site}\},\mathrm{payout}(d,f),U)
-\mathrm{fault}(d,f,t,U)\\
&+\mathrm{masked}(t,\mathrm{expand}(d),\mathrm{rebate}(d,f),U)
=\mathrm{masked}(t,d.\mathrm{support},f,U).
\end{aligned} \tag{13}
\]

If `expand d` is healthy, its two contained supports are healthy and (13) is the literal cancellation `f(1)+payout+(f−f(1)−payout)=f`. If it is unhealthy, the enlarged masked rebate is zero and inserting the second branch of (12) leaves exactly the original masked `f`. Thus neither a mask derivative nor a statement through a discontinuous indicator is used.

### The exact coefficient and derivative losses

If `p.supBounds d.site d.support f c`, the source's diagonal direction gives

\[
p.\mathrm{threshold}^{2}|\mathrm{coeff}(f,d.\mathrm{site},b,b)|\le c.
\tag{14}
\]

For its direction `u = (p.threshold/2) • (w b+w c)`, where `w i = (wedge i (spike G)).field d.site`, bilinearity and symmetry give

\[
4\,\mathrm{leftDerivs}(f,[u,u],1)
=p.\mathrm{threshold}^{2}
\bigl(\mathrm{coeff}(f,d.\mathrm{site},b,b)
 +\mathrm{coeff}(f,d.\mathrm{site},c,c)
 +2\mathrm{coeff}(f,d.\mathrm{site},b,c)\bigr).
\tag{15}
\]

Both directions satisfy (7). Consequently,

\[
\begin{aligned}
2p.\mathrm{threshold}^{2}|\mathrm{coeff}(f,d.\mathrm{site},b,c)|
&\le4c+c+c=6c,\\
p.\mathrm{threshold}^{2}|\mathrm{coeff}(f,d.\mathrm{site},b,c)|&\le3c.
\end{aligned} \tag{16}
\]

The source's all-order scalar constants, without suppressing their group dependence, are

\[
\begin{aligned}
\mathrm{pairingCost}(E,m)
 &=2^m\|\mathrm{innerSL}_{\mathbb R}:E\to_L E\to_L\mathbb R\|,\\
\mathrm{feeWalk}(G,L,P,m)
 &=G.\mathrm{colorScale}+\|1:G.\mathrm{Mat}\|
 \bigl(1+G.\mathrm{colorScale}(1+L)^P L\bigr)^m,\\
\mathrm{colorBill}(G,L,P,m)
 &=G.\mathrm{colorScale}^{-1}\mathrm{feeWalk}(G,L,P,m),\\
\mathrm{pairBill}(G,p)
 &=\mathrm{pairingCost}(G.\mathrm{Color},p.\mathrm{order})
   \mathrm{colorBill}(G,4,p.\mathrm{power},p.\mathrm{order})^2,\\
\mathrm{multiplier}(G,p)
 &=\tfrac12\,|\mathrm{PlaqAxes}|^2\,3\mathrm{pairBill}(G,p)
 =54\mathrm{pairBill}(G,p),\\
\mathrm{resetLoss}(G,p)&=2+54\mathrm{pairBill}(G,p).
\end{aligned} \tag{17}
\]

Here `PlaqAxes = {(i,j) : Fin 4 × Fin 4 | i<j}` has six elements. The clover estimate bounds every derivative in (7) by `colorBill(G,4,p.power,p.order) p.threshold`; the bilinear Leibniz estimate gives `pairBill p.threshold²`. Multiplying the bound (16) by the `1/2` in `counter` and summing its complete 36 coefficient positions gives `54 pairBill c`. The constant function `f(1)` costs at most `c`. Therefore

\[
\begin{aligned}
&p.\mathrm{supBounds}\bigl(d.\mathrm{site},\mathrm{expand}(d),
 \mathrm{rebate}(d,f),\mathrm{resetLoss}(G,p)c\bigr),\\
&\forall U,\quad
\|\mathrm{fault}(d,f,p.\mathrm{threshold},U)\|
\le\mathrm{resetLoss}(G,p)c.
\end{aligned} \tag{18}
\]

`rebate 1 = 0`. When the enlarged support is nonwrapping, the exact affine clover derivative and the full Hessian-curl identity give zero affine Hessian for `rebate`; polarization supplies the mixed directions. No such vanishing assertion is required on wrapping supports. `fault` is measurable, gauge invariant, `UsesFinal` on `expand d`, and its nonzero value implies an actual flag in `expand d`.

The elementary identities (13)–(18) are reconstructed here. The primitive full holonomy derivative estimate and the invariant-color/Hessian-curl identities are source imports, namely `Clover.counter_bill`, `label_color`, `LinearJet.hessian_curl`, and `Lines.counter_diag`; this note does not replace their Lie-theoretic proofs.

## 4. Fully calculated support payment: `+3` to `+1`

The finite torus geometry used by `Quotes.enlarging` is

\[
\begin{aligned}
\mathrm{coverNumber}(p.B,\mathrm{expand}(d))
&\le \mathrm{coverNumber}(p.B,d.\mathrm{support})+81,\\
x\in\mathrm{expand}(d)\quad&\Longrightarrow\quad
\mathrm{separation}(x,d.\mathrm{site})
\le(4p.B+2)\bigl(1+\mathrm{coverNumber}(p.B,d.\mathrm{support})\bigr).
\end{aligned} \tag{19}
\]

The first inequality uses `2 ≤ p.B` and the source tile estimate `coverNumber(p.B,halo(p.B,{o})) ≤ 3⁴ = 81`; the original support and the added halo meet at the anchor. The second uses the actual support extent and the radius-two halo. Both statements include wrapping supports and balls larger than the side.

At a fixed anchor, (18)–(19) immediately give

\[
\begin{aligned}
&\sum_{i:(X.\mathrm{reg}_i).\mathrm{site}=o}
\mathrm{resetLoss}(G,p)u_i
e^{p.\mathrm{supportExponent}\,
\mathrm{coverNumber}(p.B,\mathrm{expand}(X.\mathrm{reg}_i))}\\
&\qquad\le e^{81p.\mathrm{supportExponent}}
\mathrm{resetLoss}(G,p)H
=\mathrm{resetFee}(G,p)H.
\end{aligned} \tag{20}
\]

The every-site estimate requires an additional calculation. Fix `x` and a finite set of contributing labels. Group it by
`j = coverNumber(p.B,(X.reg i).support)`. For each such group, (19) places its anchors in the ball of radius `(4p.B+2)(1+j)` around `x`. The number of anchors is at most

\[
\bigl(2(4p.B+2)(1+j)+1\bigr)^4
\le(8p.B+5)^4(1+j)^4.
\tag{21}
\]

At each anchor, (10) bounds the sum of the `u i` in that group by
`H exp(−(p.supportExponent+3)j)`. Applying (19) to the target exponent gives the complete group payment

\[
\begin{aligned}
&\sum_{\substack{i:x\in\mathrm{expand}(X.\mathrm{reg}_i)\\
\mathrm{coverNumber}(p.B,(X.\mathrm{reg}_i).\mathrm{support})=j}}
\mathrm{resetLoss}(G,p)u_i
e^{(p.\mathrm{supportExponent}+1)
\mathrm{coverNumber}(p.B,\mathrm{expand}(X.\mathrm{reg}_i))}\\
&\quad\le
\mathrm{resetLoss}(G,p)H
e^{81(p.\mathrm{supportExponent}+1)}
(8p.B+5)^4(1+j)^4e^{-2j}.
\end{aligned} \tag{22}
\]

The fourth term of the exponential series, evaluated at `1+j ≥ 0`, gives

\[
\frac{(1+j)^4}{4!}\le e^{1+j},\qquad
(1+j)^4e^{-2j}\le24e\,e^{-j}.
\tag{23}
\]

Since `0<e⁻¹<1`, summing every `j ≥ 0` in (22) gives

\[
\boxed{\begin{aligned}
\mathrm{softReset}(G,p,H)
&=\frac{24e^{81(p.\mathrm{supportExponent}+1)+1}
(8p.B+5)^4\mathrm{resetLoss}(G,p)H}{1-e^{-1}},\\
&\mathrm{Ac.Hit}\bigl(\mathrm{expand}\circ X.\mathrm{reg},p.B,
 i\mapsto\mathrm{resetLoss}(G,p)u_i,\\[-2pt]
&\hspace{136pt}p.\mathrm{supportExponent}+1,
 \mathrm{softReset}(G,p,H)\bigr).
\end{aligned}} \tag{24}
\]

The proof first bounds every finite subsum by the same number, which proves summability and the infinite bound for the nonnegative family. It introduces no volume multiplier. Equation (24) is the full specialization of `Footprint.assigned` used by `Quotes.enlarging`, with `P=1`, `W=4p.B+2`, `k=0`, `ε=1`, `v=81`, `v′=1` and the exact reserve check

\[
(p.\mathrm{supportExponent}+1)\cdot1+2\cdot1
=p.\mathrm{supportExponent}+3.
\tag{25}
\]

One unit pays the fourth-degree anchor count through (23); the remaining unit produces the summable geometric series. The further `+1` retained in (24) pays the final merger in Section 7.

## 5. Every output label and every row payment

The source uses `Seat n = Signed × Site n`, containing all signed frames and all anchors. `Low = PlaqAxes × (Unit ⊕ (Nat × Nat))` contains the direct quadratic term and every pair of path rows. `High = Nat ⊕ Nat` contains every cubic and every quartic atom. Their supports retain their complete walks. The output alphabets are exactly

\[
\begin{aligned}
\mathrm{EKey}(n)&=\mathbb N\oplus
 ((\mathrm{Seat}(n)\times\mathrm{Low})\oplus
   (\mathrm{Seat}(n)\times\mathrm{High})),\\
\mathrm{LKey}(n)&=\mathbb N\oplus(\mathrm{Seat}(n)\times\mathrm{Low}).
\end{aligned} \tag{26}
\]

| Alphabet entry | Full coefficient assigned by `fill` | Actual support |
|---|---|---|
| Original regular label `i` | `rebate (X.reg i) (v.logRead i)` | `expand (X.reg i)` |
| Low row `(z,d)` | `d.fresh R c 0 (factor*Δ) ∘ z.view` | `z.spread (d.home R p 0)` |
| High row `(z,d)` | `d.fresh R 0 (factor*α) (factor*Δ) ∘ z.view` | `z.spread (d.home R 0)` |
| Original forced label `i` | `v.hardRead i` | `(X.hard i).support`, original inventory and predicate |
| Original discrepancy label `i` | `fault (X.reg i) (v.logRead i) p.threshold` | `expand (X.reg i)` |
| Low discrepancy `(z,d)` | `d.loan R c 0 p (factor*α) (factor*Δ) ∘ z.view` | `z.spread (d.home R p 0)` |

`factor = 1/|Signed|`. The numbering maps are equivalences, and all sums run over the complete alphabets (26).

For a low row at anchor `x`, the exact identity is

\[
\begin{aligned}
&(\alpha+\Delta)d.\mathrm{live}(R,c,p,x,U)
 +\mathrm{masked}\bigl(p.\mathrm{threshold},d.\mathrm{home}(R,p,x),
 d.\mathrm{fresh}(R,c,x,\Delta),U\bigr)\\
&\quad=\alpha d.\mathrm{maskedPlain}(R,c,x,p,U)
 +\Delta d.\mathrm{mark}(R,c)
 \mathrm{masked}\bigl(p.\mathrm{threshold},\{x\},d.\mathrm{proxy}(R,x),U\bigr)
 +d.\mathrm{loan}(R,c,x,p,\alpha,\Delta,U).
\end{aligned} \tag{27}
\]

`fresh = Δ mark (proxy−plain)`; `loan` is zero when its full home is healthy and is the exact discrepancy on its complement. For every high atom, `fresh = −(α+Δ) plain` uses the same full footprint mask; hence no separate high discrepancy is needed. The exact affine quadratic response of `proxy` and `plain` is the same. Cubic and quartic atoms have zero second derivative at the flat field. These facts supply the regular-family normalization for every entry of (26), under the nonwrapping guard required by `RegularFamily`.

The unrotated bounds are `|Δ| p.threshold² |d.mark| lowCost` for low rows and `|α+Δ| p.threshold³ High.price` for high rows. The latter retains the complete source atom and uses only `arity ∈ {3,4}` and `p.threshold ≤ 1`. Signed transport multiplies these derivative budgets by

\[
\mathrm{turnFee}(p)=\bigl(2\,2^{p.\mathrm{power}}\bigr)^{p.\mathrm{order}}.
\tag{28}
\]

The price definitions are as follows. `momentPrice(s,η)=e^η s!/η^s` for `η>0`; `margin` and `slotCost` are the source's full path derivative constants.

\[
\begin{aligned}
\mathrm{margin}(G,P,l)&=2(G.\mathrm{colorScale}+1)2^P(1+l)^{P+1},\\
\mathrm{slotCost}(G,P,k,l)&=
(1+G.\mathrm{colorScale}^{-1}\|1:G.\mathrm{Mat}\|)
\mathrm{margin}(G,P,l)^k,\\
\mathrm{faceCost}(G,p)&=(2G.\mathrm{colorScale}^2)^{-1}
 \mathrm{pairingCost}(G.\mathrm{Mat},p.\mathrm{order})
 \mathrm{feeWalk}(G,4,p.\mathrm{power},p.\mathrm{order})^2,\\
\mathrm{rowCost}(G,p,l)&=\tfrac12
 \mathrm{pairingCost}(G.\mathrm{Color},p.\mathrm{order})
 \mathrm{slotCost}(G,p.\mathrm{power},p.\mathrm{order},l)^2,\\
\mathrm{lowCost}(G,p,l)&=\tfrac12\mathrm{pairBill}(G,p)
 +\mathrm{faceCost}(G,p)+\mathrm{rowCost}(G,p,l),\\
\mathrm{rowDegree}(p)&=2(p.\mathrm{power}+1)p.\mathrm{order},\\
\mathrm{lowFee}(G,p,\sigma)&=\mathrm{lowCost}(G,p,0)
 \mathrm{momentPrice}(\mathrm{rowDegree}(p),\sigma/2),\\
\mathrm{startup}(G,k,P,i)&=2^i\bigl(2^i\mathrm{slotCost}(G,P,i,0)\bigr)^k,\\
\mathrm{grade}(k,P,i)&=(P+1)ik,\\
\mathrm{highFee}(G,k,p,\sigma)&=\mathrm{startup}(G,k,p.\mathrm{power},p.\mathrm{order})
 \mathrm{momentPrice}(\mathrm{grade}(k,p.\mathrm{power},p.\mathrm{order}),\sigma/2),\\
\mathrm{both}(G,p,\sigma)&=\mathrm{highFee}(G,3,p,\sigma)
 +\mathrm{highFee}(G,4,p,\sigma),\\
\mathrm{lowerSize}(c,C)&=6(c.\mathrm{direct}+C^2),\\
\mathrm{anchoredFee}(p,\mathrm{count})&=|\mathrm{Signed}|
 e^{p.\mathrm{supportExponent}\,\mathrm{count}},\\
\mathrm{lowBase}(G,c,p,\sigma,C)&=\mathrm{anchoredFee}(p,85)
 \mathrm{lowFee}(G,p,\sigma)\mathrm{lowerSize}(c,C),\\
\mathrm{highBase}(G,p,\sigma,C)&=\mathrm{anchoredFee}(p,9)
 \mathrm{both}(G,p,\sigma)(C+C).
\end{aligned} \tag{29}
\]

The constants `85` and `9` come from the source's actual footprints:

\[
\begin{aligned}
p.B\,\mathrm{coverNumber}(p.B,d.\mathrm{home}(R,p,x))
 &\le85p.B+d.\mathrm{length}(R)\qquad(d:\mathrm{Low}),\\
p.B\,\mathrm{coverNumber}(p.B,d.\mathrm{home}(R,x))
 &\le9p.B+d.\mathrm{length}(R)\qquad(d:\mathrm{High}).
\end{aligned} \tag{30}
\]

The low bound is the `81`-tile bound plus the two complete walk-support payments; the high bound uses the whole cubic or quartic atom footprint. `R.Bounds` pays the complete low row sum by `lowerSize(c,C)` at path exponent `σ`, and the cubic and quartic atom sums by `C` each. The exact inequality

\[
(1+l)^s\le\mathrm{momentPrice}(s,\eta)e^{\eta l}
\tag{31}
\]

follows from `(η(1+l))^s/s! ≤ exp(η(1+l))`; it pays the derivative polynomials while leaving path exponent `σ/2` for (30).

The low discrepancy has norm at most

\[
\left(|\alpha+\Delta|\cdot2p.\mathrm{threshold}
 +\frac{|\Delta|}{2}\mathrm{pairBill}(G,p)p.\mathrm{threshold}^2\right)
e^{d.\mathrm{length}(R)/c.\mathrm{relaxation}}|d.\mathrm{mark}(R,c)|.
\tag{32}
\]

`12 ≤ c.relaxation σ` implies `1/c.relaxation ≤ σ/4`; thus its displayed path exponential plus exponent `3σ/4` is paid by the full exponent `σ`. Applying `Footprint.assigned` with `W=p.B`, `ε=σ/4`, `v=85`, `v′=1/p.B` gives the exact remaining fee

\[
\boxed{\mathrm{lowHard}(p,c,\sigma,C)=
\frac{24e^{85(p.\mathrm{supportExponent}+1)+\sigma/4}
|\mathrm{Signed}|\,\mathrm{lowerSize}(c,C)(2p.B+1)^4
(\sigma/4)^{-4}}{1-e^{-\sigma/4}}.} \tag{33}
\]

Here the reserve check is `(p.supportExponent+1)/p.B+2(σ/4) ≤ 3σ/4`, exactly (2). Equations (29)–(33) preserve every row; no restriction to nearest paths or to selected cubic/quartic coefficients is made.

## 6. The full regular and discrepancy inequalities

The source's isotropy argument sums the actual coefficients over all labels at a fixed anchor and uses the complete `Moves` permutations. Signed axis reflections annihilate mixed axis entries and axis permutations identify diagonal entries. The actual common diagonal `delta(X.read v)` satisfies

\[
p.\mathrm{threshold}^{2}|\mathrm{delta}(X.\mathrm{read}\,v)|\le H.
\tag{34}
\]

This follows from the diagonal estimate (14), absolute anchored summation, and `Local.unweighted`; it uses no factor `3` from the mixed bound. With the source variable `Δ = delta(X.read v)`, (34) yields

\[
\begin{aligned}
|\alpha+\Delta|p.\mathrm{threshold}^3
&\le|\alpha|p.\mathrm{threshold}^3+H,\\
\mathrm{hitPower}(p,G,\alpha,\Delta)
&\le\mathrm{hitNeed}(p,G,\alpha,H),\\
\mathrm{hitNeed}(p,G,\alpha,H)
&=\left(|\alpha|+\frac{H}{p.\mathrm{threshold}^2}\right)
2p.\mathrm{threshold}+\frac H2\mathrm{pairBill}(G,p).
\end{aligned} \tag{35}
\]

Adding all three regular species and both discrepancy species therefore gives the exact source invoices

\[
\boxed{\begin{aligned}
\mathrm{regularNeed}(G,p,c,\sigma,C,\alpha,H)
={}&\mathrm{resetFee}(G,p)H\\
&+\mathrm{turnFee}(p)\Bigl[
H\,\mathrm{lowBase}(G,c,p,\sigma,C)\\
&\hspace{55pt}+
(|\alpha|p.\mathrm{threshold}^3+H)
\mathrm{highBase}(G,p,\sigma,C)\Bigr],\\
\mathrm{softNeed}(G,p,c,\sigma,C,\alpha,H)
={}&\mathrm{softReset}(G,p,H)\\
&+\mathrm{hitNeed}(p,G,\alpha,H)\,
\mathrm{lowHard}(p,c,\sigma,C).
\end{aligned}} \tag{36}
\]

`quoteE` assigns precisely `resetLoss u i`, the rotated low-row coefficient in (29), and the rotated high-atom coefficient. `quoteL` assigns `resetLoss u i` and (32). `Local.quote_regular`, `quote_soft`, and `quote_family` prove their individual derivative bounds and joint anchored/site sums. The old forced family uses its unchanged `k i` in (10).

Every discrepancy also satisfies `visits`, gauge invariance, measurability, and `UsesFinal` on its assigned support. `Local.fittings` transports the original labels by their actual permutations and the new `(seat,row)` labels by `Seat.move`. Thus all structural fields needed by the final merger have already been supplied before the numerical condition (3) is used.

## 7. Final distinct-address forced merger: full quantitative proof

This merger uses each label at most once. Its input `Pipes` has the regular, old forced, and discrepancy alphabets from Section 5. `Tap` stores their coefficient functions. `Label = Nat ⊕ Nat`; its left labels are old forced terms and its right labels are discrepancies. For the source's tap `d`,

\[
\begin{aligned}
\mathrm{reach}(d,\mathrm{inl}\,i,U)&=d.\mathrm{forced}_i(U),\\
\mathrm{reach}(d,\mathrm{inr}\,i,U)&=e^{d.\mathrm{logarithm}_i(U)}-1.
\end{aligned} \tag{37}
\]

`patch` is the corresponding full support. A `Pellet` is a finite label set with at least one left label, connected by patch intersections, and with pairwise disjoint supports of its left labels. Its `skin` is the union of all patches; its `plot` is the union of the original left inventories. Its extra test requires **every original left address to be eligible**. `solid` is the product of (37) if the new full address is eligible and zero otherwise.

`Payments.Rates(B,w,a,b,κ)` means

\[
\begin{gathered}
\kappa,a,b\ge0,\quad b\le1,\qquad
\mathrm{inflation}(a,b,\kappa)=e^\kappa a+2b,\\
(2B+1)^4\mathrm{inflation}(a,b,\kappa)\le1,\\
\mathrm{Bid.quote}(\kappa,\mathrm{inflation}(a,b,\kappa))\le w,\qquad
\mathrm{Bid.quote}(\kappa,\gamma)=e^{-\kappa}(e^\gamma-1).
\end{gathered} \tag{38}
\]

Let the source's nonnegative old and discrepancy weights `p i`, `q i` have their `+1`-exponent hit bounds `a,b`. Each discrepancy support is nonempty. Evaluating its hit sum at one of its sites gives `q i ≤ b ≤ 1`; therefore

\[
|e^{d.\mathrm{logarithm}_i(U)}-1|
\le2|d.\mathrm{logarithm}_i(U)|\le2q_i.
\tag{39}
\]

The source's `blend` gives weight `e^κ p i` to each left label and `2q i` to each right label. Its total hit budget at exponent `P.supportExponent+1` is exactly `inflation(a,b,κ)`. The actual left factor has the additional multiplier `e⁻κ`; right factors have multiplier one.

### Why the merger costs exactly `exp γ − 1`

We use the source's notation in `Ac.Table` and `Ac.Tree`: `X i` is a patch, `D` a finite pool of labels, `Y` a support, `f i ≥ 0` a weight, `a ≥ 0` a support exponent, and `M` a cover radius. `Pack X Y s` says every connected component of `s` meets `Y`. `film X D Y f` is the sum of `∏_{i∈s} f i` over these `s ⊆ D`, including the empty set. `buds X D Y` contains the labels of `D` whose patches meet `Y`.

Choose one `Y`-touching label from each connected component of `s`. Removing that root leaves a pack touching its patch. Different components have different roots; their choices reconstruct `s` uniquely. Allowing all root choices and all such remaining packs enlarges the nonnegative sum, so

\[
\mathrm{film}(X,D,Y,f)
\le\prod_{i\in\mathrm{buds}(X,D,Y)}
\left[1+f_i\,\mathrm{film}(X,D\setminus\{i\},X_i,f)\right].
\tag{40}
\]

Assume the exact source hypotheses

\[
\mathrm{Ac.Hit}(X,M,f,a+1,\gamma),\qquad
0\le\gamma,\qquad(2M+1)^4\gamma\le1.
\tag{41}
\]

Strong induction on the finite pool `D`, applied to weights `f i exp(a coverNumber(M,X i))`, gives for every `Y`

\[
\begin{aligned}
&\mathrm{film}\bigl(X,D,Y,
 i\mapsto f_i e^{a\,\mathrm{coverNumber}(M,X_i)}\bigr)\\
&\quad\le
\prod_{i\in\mathrm{buds}(X,D,Y)}
\left[1+f_i e^{(a+1)\,\mathrm{coverNumber}(M,X_i)}\right]\\
&\quad\le
\exp\!\left(\sum_{i\in\mathrm{buds}(X,D,Y)}
 f_i e^{(a+1)\,\mathrm{coverNumber}(M,X_i)}\right)\\
&\quad\le e^{|Y|\gamma}
\le e^{\mathrm{coverNumber}(M,Y)}.
\end{aligned} \tag{42}
\]

The induction hypothesis is available because `D\{i}` is a strict subset for every root in `buds`. The third line uses `1+t ≤ e^t`. Every root meets some site of `Y`, so the next inequality follows by summing (41) over `Y`, allowing repeated charges only in this upper bound. The final inequality uses the source geometric estimate

\[
|Y|\le(2M+1)^4\mathrm{coverNumber}(M,Y)
\tag{43}
\]

and (41). This proves the induction without a volume-dependent constant.

For a connected nonempty set `s`, the full union satisfies

\[
\mathrm{coverNumber}\!\left(M,\bigcup_{i\in s}X_i\right)
\le\sum_{i\in s}\mathrm{coverNumber}(M,X_i).
\tag{44}
\]

The source proves this by adjoining an intersecting patch along a connected chain, using the cover inequality for meeting supports at each addition. Every connected set containing the site `x` is a nonempty pack touching `{x}`. Apply the stronger penultimate bound `e^{|Y|γ}` in (42) with `Y={x}`, remove the empty product `1`, and use (44). Every finite subfamily then satisfies

\[
\sum_{\substack{s:\mathrm{Ac.Spark}(X,s)\\x\in\bigcup_{i\in s}X_i}}
e^{a\,\mathrm{coverNumber}(M,\bigcup_{i\in s}X_i)}
\prod_{i\in s}f_i\le e^\gamma-1.
\tag{45}
\]

Nonnegativity gives summability of the entire countable family. Each actual pellet contains at least one left label. Since `κ ≥ 0`, the product of all its left factors `e⁻κ` is at most `e⁻κ`. Its true eligibility predicates can only restrict the majorant. Thus `H02.answer` gives

\[
\boxed{\mathrm{KBound}\bigl(P,e^{-\kappa}(e^\gamma-1)\bigr)}.
\tag{46}
\]

Using (38) gives the target forced budget. This is the full analytic estimate behind `Payments.tender`. It has no factorial division because each address occurs at most once. The repeated-address logarithm and its factorials in PR114 are a different operation.

### Why the same merger preserves the complete gas

Absolute summability expands

\[
e^{\sum_i d.\mathrm{logarithm}_i(U)}
=\sum_{s\text{ finite}}\prod_{i\in s}
\bigl(e^{d.\mathrm{logarithm}_i(U)}-1\bigr).
\tag{47}
\]

Multiply by the original gas and retain its original eligibility conditions. If a right factor in a nonzero term is nonzero, its logarithm is nonzero, so `visits` supplies an actual flag in its patch. The old gas term covers every flag by its left inventories. Therefore the connected component of this right label contains a left label. Every connected component is consequently a pellet, with its full support union, old inventory union, and every old predicate. Conversely, a compatible eligible family of pellets uniquely flattens to the original left/right set. This is the nonzero-term bijection in `H01.answer` and proves

\[
\mathrm{gas}(\mathrm{fused},P,U)
=\mathrm{gas}(\mathrm{original},P,U)
e^{\sum_i d.\mathrm{logarithm}_i(U)}.
\tag{48}
\]

The passage between sums uses absolute summability; zero terms are handled directly. `H03.answer` transports the seven forced-family fields through finite products and exact eligibility, and lifts the two input label permutations to the pellet permutation. The new supports, inventories, tests, and coefficients all transform, not just the value of the sum. `Ingredients.gates` retains the complete regular-family data and regular bound from Section 6 and adds (46) and those structural fields. This proves all of (5).

## 8. Exact evaluator: vacuum, coupling, every path, and every mask

The source's `heads p o` is the singleton-masked half squared norm of the **full** clover flux at `o`. `dust X p v i` is the exact fault from (12); `untagged X p v i` is the enlarged masked rebate. Absolute summation of (13), followed by the actual isotropy identity, gives

\[
\begin{aligned}
\sum_i v.\mathrm{logRead}_i(1)
&+\Delta\sum_o\mathrm{heads}(p,o,U)
-\sum_i\mathrm{dust}(X,p,v,i,U)\\
&+\sum_i\mathrm{untagged}(X,p,v,i,U)
=(X.\mathrm{read}\,v).\mathrm{additive}(p,U).
\end{aligned} \tag{49}
\]

`layer f` averages over every signed frame and sums over every site and every row, with the exact `factor` in Section 5. `fade R c p Δ` and `upperFade R p α Δ` are the masked full low and high fresh terms. Summing (27) and the high-atom identities gives

\[
\begin{aligned}
(\alpha+\Delta)\mathrm{kinetic}(R,c,p,U)
&+\mathrm{layer}(\mathrm{fade}(R,c,p,\Delta),U)
 +\mathrm{layer}(\mathrm{upperFade}(R,p,\alpha,\Delta),U)\\
&=\alpha\mathrm{receipt}(R,c,p,U)
 +\Delta\sum_o\mathrm{heads}(p,o,U)\\
&\qquad+\mathrm{layer}\bigl(d\mapsto d.\mathrm{loan}(R,c,0,p,\alpha,\Delta),U\bigr).
\end{aligned} \tag{50}
\]

The two actual channel values differ by exactly `(α+Δ) kinetic(R,c,p,U)` when their coupling arguments differ by `α+Δ`; every non-kinetic channel is retained. The source `Rep.exponent` is `τ sites n − inChannels − additive`. Substituting (4), (49), and (50) therefore yields

\[
\begin{aligned}
&\Bigl(\mathrm{trunk}\bigl(R,c,p,\mathrm{shelves}(X,R,p),
 \mathrm{branch}(X,R,c,p,v,\alpha),\\[-2pt]
&\hspace{103pt}\beta+\alpha+\Delta,\mathrm{vac}(v,\tau)\bigr)\Bigr).\mathrm{exponent}(U)\\
&\qquad+\sum_i\mathrm{branch}(X,R,c,p,v,\alpha).\mathrm{logarithm}_i(U)\\
&=(\mathrm{frozen}(X,R,c,p,v,\beta,\tau)).\mathrm{exponent}(U)
 -\alpha\mathrm{receipt}(R,c,p,U).
\end{aligned} \tag{51}
\]

The old forced gas is unchanged before the merger. Exponentiating (51), multiplying by that entire gas, and using (48) proves (6), where

\[
\mathrm{earlyValue}(X,R,c,p,v,\beta,\tau,\alpha,U)
=(\mathrm{frozen}(X,R,c,p,v,\beta,\tau)).\mathrm{eval}(U)
e^{-\alpha\mathrm{receipt}(R,c,p,U)}.
\tag{52}
\]

No normalization constant is lost: the complete sum of the flat values appears in `vac`, with denominator `sites n = (n.val)^4`. The scalar root-selection and coupling equation used later by `Return.records` remain the separate calculation already reconstructed in PR113.

## 9. The stage fraction is calculated before the physical call

For the actual stage `S`, `probe S` has the same derivative order, power, and support exponent as `S`, with dummy radius and threshold both one. `Same S p` requires equality of those first three parameters only. Define exactly as the source

\[
\begin{aligned}
\mathrm{base}(G,S)&=\mathrm{resetFee}(G,\mathrm{probe}(S))\\
&\quad+\mathrm{turnFee}(\mathrm{probe}(S))
\bigl(\mathrm{lowBase}(G,S.\mathrm{clip},\mathrm{probe}(S),S.\mathrm{width},S.\mathrm{paths})\\
&\hspace{141pt}+\mathrm{highBase}(G,\mathrm{probe}(S),S.\mathrm{width},S.\mathrm{paths})\bigr),\\
\mathrm{top}(G,S)&=\mathrm{turnFee}(\mathrm{probe}(S))
\mathrm{highBase}(G,\mathrm{probe}(S),S.\mathrm{width},S.\mathrm{paths}),\\
\mathrm{credit}(G,S)&=\frac1{64(1+\mathrm{base}(G,S))}.
\end{aligned} \tag{53}
\]

The cancellation of all radius and threshold dependence in the coefficient of `H` in (36) is exact:

\[
\mathrm{regularNeed}(G,p,S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths},\alpha,H)
=\mathrm{base}(G,S)H+\mathrm{top}(G,S)|\alpha|p.\mathrm{threshold}^3.
\tag{54}
\]

Since `base ≥ 0`,

\[
0<\mathrm{credit}(G,S)\le\frac1{64},\qquad
\mathrm{base}(G,S)\mathrm{credit}(G,S)\le\frac1{64}.
\tag{55}
\]

`Currency.cash` takes `H = credit(G,S) δE x`, with the source's `δE x = (gap x)^{11/5}`, `p.B=cover x`, and `p.threshold=plain.t x`. For fixed `|α| ≤ U`, its explicit late-cubic inequality is

\[
64\mathrm{top}(G,S)U\,p.\mathrm{threshold}^3\le\delta E(x).
\tag{56}
\]

Equations (54)–(56) give, without an unrecorded numerical factor,

\[
\boxed{\mathrm{regularNeed}(G,p,S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths},\alpha,H)
\le\frac{\delta E(x)}{64}+\frac{\delta E(x)}{64}
=\frac{\delta E(x)}{32}.} \tag{57}
\]

For the forced cost, the elementary bounds `8p.B+5 ≤ 13(1+p.B)` and `2p.B+1 ≤ 3(1+p.B)` in (24), (33) give

\[
\begin{aligned}
\mathrm{softReset}(G,p,H)&\le
\mathrm{softReset}(G,\mathrm{probe}(S),1)(1+p.B)^4H,\\
\mathrm{lowHard}(p,S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths})
&\le\mathrm{lowHard}(\mathrm{probe}(S),S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths})(1+p.B)^4.
\end{aligned} \tag{58}
\]

Their exact dummy-radius constants are `13⁴=28561` and `3⁴=81`. If `0 ≤ H ≤ p.threshold²` and `|α| ≤ U`, then `H ≤ p.threshold`, `H/p.threshold² ≤ 1`, and

\[
\begin{aligned}
\mathrm{softCeiling}(G,S,U)
={}&\mathrm{softReset}(G,\mathrm{probe}(S),1)\\
&+\left(2(U+1)+\tfrac12\mathrm{pairBill}(G,\mathrm{probe}(S))\right)
\mathrm{lowHard}(\mathrm{probe}(S),S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths}),\\
\mathrm{softNeed}(G,p,S.\mathrm{clip},S.\mathrm{width},S.\mathrm{paths},\alpha,H)
&\le\mathrm{softCeiling}(G,S,U)(1+p.B)^4p.\mathrm{threshold}.
\end{aligned} \tag{59}
\]

For `x>1`, `0<gap x≤1`, so `δE x=(gap x)^{11/5}≤(gap x)^2≤p.threshold²`; (55) supplies the hypothesis on `H`. The source's proved eventual inequality `small_expenses` gives, for the fixed nonnegative coupling-calendar shift `c`,

\[
\mathrm{softCeiling}(G,S,U)(1+\mathrm{cover}(x))^4\mathrm{plain}.t(x)
\le\mathrm{gap}(x+c)^{1/2}.
\tag{60}
\]

`Forecast.pair.currency` then supplies all of (38), simultaneously for every `β` in `inBand (x+c) β`, with old forced input `Forecast.pair.strong (x+c) β`, discrepancy budget `Forecast.pair.mild (x+c)`, and output

\[
\exp\!\left(-\mathrm{Pairing.kGoal}(F,x+c,\beta)\right).
\tag{61}
\]

The eventual inequalities in this paragraph are quantified source theorems, not replacements by an informal asymptotic. This note reconstructs the finite inequalities (53)–(59); it imports `late_cubic`, `small_expenses`, and `Forecast.pair.currency` for the existence of the prescribed sufficiently late threshold.

`Opening.open_shop` purchases these numerical requirements before the `Bar` and `Wait` levels are finalized. `Opening.now` uses the actual input band and actual stage transition to construct `Return.Prices`. Its `closes` field enlarges the regular budget `allowance/32` to `allowance` and bounds (61) by both `forcedAllowance` and the required strong forcing rate. The `regular`, `forced`, and `moves` fields of `Valid` are unchanged by this numerical weakening.

## 10. Where the actual physical `Local` input is produced

The exact physical endpoint is `Rain.glazing : Use.Offering A.B S p (radiusW Y)`. It is constructed for each actual transition with `m<N`, side `A.B.a.S.side m n`, an actual input curve `Q`, and every input representation on that curve satisfying both `Lives A.B.bake N (m+1) n` and its actual coupling-band condition. Its hypotheses include

```text
Roof.Sheltered (C:=T) (B:=Y)
  A bt u t r Bn J P L R S (1/16) (1/16) (1/8) E q η
WorksIn R A.post A.delay S
AsDivisors A.B.a.S
∀ j i, StepStages j i → (C j i).table = X.O
```

These are the physical stock, inherited-activity, calendar, geometry, and packet invoices; they are not consequences of the abstract inequalities (24) or (46).

`Rain.glazing` obtains the actual `Roof.Embrasure`, an actual `Zeal` from `Rain.learns`, and a single integer `d` from `Rain.topped` for the entire fixed compact parameter interval. It returns `opening`, `paint`, the scalar `stanzaFee`, the selected tree, bookings, the exact physical atlas, the full `Collection.Local`, and its comparison data, all on the same labels.

For this physical source, the following names are already local source notation: `B = A.B.a.budget m`, `x₀ = A.B.a.clock.hatBeta m`, `Jp = A.B.a.clock.J (m+1)`, `Ip = A.B.a.clock.J m`, `L₀ = D.L Jp`, `g = gold G L₀ x₀`, `k = Rain.lint C A m`, and `e = Trio.base k (radiusB x₀)`. `Rain.topped` supplies simultaneously

\[
\begin{aligned}
&\forall x\in s,\ \forall i,\quad
B.\mathrm{supBounds}\bigl(i,\mathrm{neighbors}(e,i),
\mathrm{beacons}(H,he,W,d,x,i),\mathrm{gleam}\bigr),\\
&\forall x\in s,\quad
\mathrm{Meadow.Budget}\left(B,H.\mathrm{doors}.\mathrm{reg},
 (\mathrm{uptick}(H,d,x)).\mathrm{logRead},
 \tfrac3{16}\mathrm{forecastE}(A.B.a,m)
 +(\mathrm{turnFee}(B)+1)g\right).
\end{aligned} \tag{62}
\]

The first line comes from `Rain.shoePay`: actual all-ordered-direction bounds through `B.order`, the inherited stationary/local coefficient producer, and `Trio.kinds` on every installed stencil. The second is `Rain.above`: `Meadow.cashier` plus the actual `H.society` and `Meadow.podiumAll` inputs. Their conjunction is `Rain.topped`.

The beacon at `i` has support `neighbors e i`, whose cover is bounded by `coverTicket k`. Its anchored price is therefore exactly

\[
\mathrm{gleam}\,\exp\!\left(\mathrm{preExponent}(B)\mathrm{coverTicket}(k)\right).
\tag{63}
\]

`Marlin.reg_bison` adds (63) with multiplier `turnFee B`. The pre-purchased `WorksIn.terms.allot` inequality supplies

\[
\begin{aligned}
\tfrac3{16}\mathrm{forecastE}(A.B.a,m)
 +(\mathrm{turnFee}(B)+1)g
 +\mathrm{turnFee}(B)\mathrm{gleam}
 e^{\mathrm{preExponent}(B)\mathrm{coverTicket}(k)}
\le\mathrm{forecastE}(A.B.a,m).
\end{aligned} \tag{64}
\]

`Rain.varnish` combines (62)–(64), the complete forced output of `Rain.innings`, and actual whole-label transformations to build

\[
\mathrm{Collection.Local}\left(
\mathrm{opening}(H),B,\mathrm{paint}(H,he,W,d,x),
\mathrm{forecastE}(A.B.a,m),
\mathrm{forecastK}(A.B.a,m,S,(Qx).\mathrm{beta})\right).
\tag{65}
\]

For the forced part, `Rain.innings` uses the same actual inherited charge and support reserve: `(Z Jp Ip).earn ≥ B.supportExponent+3`. `Opera.backing` bounds the inherited `Cash.armK` by `forecastK/8`; the new discrepancy payment from `Marlin.tithe` is bounded by `betaF G x₀ L₀` to the power `−1/8`. The same pre-purchased `terms.allot` returns the merger rates, and `Marlin.stakes` supplies `Ingredients` at `raiser B`. These inputs are tested together, including all original eligibility conditions.

`Rain.sprint` proves the exact atlas using `H.patrons`, `Marlin.carries`, and `Beam.travels`; `stanzaFee` retains the full vacuum difference. `Rain.blinking` proves the parameter comparison on the same labels.

The inequalities in Sections 3–9 are uniform in the torus volume whenever their listed hypotheses hold. In (62) the selected `d` works uniformly over the fixed compact parameter interval; the construction does **not** state that this `d` is independent of the fixed volume, transition, or input curve. The required budget functions and stage calendar are supplied before that selection. Iterating the operation requires the actual `Use.Offering` and calendar hypotheses at every transition, not just a one-step abstract `Ingredients` object.

## 11. Complete physical source coefficients: what is supplied and what is still imported

For the finite physical source type `ι`, the source uses `Score ι = Finset ι → ℝ`, `Ways ι = ℝ → Score ι` and

\[
\mathrm{Switch.value}(t,g,r)=\sum_{i\subseteq r}t^{|i|}g(i).
\tag{66}
\]

`Switch.Paid f c` supplies a single nonnegative coefficient majorant `b` such that

\[
\begin{gathered}
\sum_{i:\mathrm{Finset}\,\iota}b(i)\le c,\\
\forall U\ \exists g:\quad
\forall t\in[0,1],\ \forall r:\mathrm{Finset}\,\iota,\quad \mathrm{Switch.value}(t,g(t),r)=f(U,t,r),\\
\forall t\in[0,1],\ \forall i,\quad |g(t,i)|\le b(i),\qquad
\lim_{t\downarrow0}g(t,i)=g(0,i).
\end{gathered} \tag{67}
\]

`Models.exact` identifies the entire zero-switch coefficient array with the limit. All finite source subsets occur in (67); the empty subset is included. `Dreams.fair` and `fairs` preserve these whole coefficients through the logarithmic and restored gas operations. Their physical suppliers are `Garden.field`, actual `Cash`, `Plot`, and `Bikes`, already traced in PR114. The uniformity in (67) is over `U` and `t` for the given finite source family and its paid majorant; the same numerical `c` is not asserted for arbitrary enlarged source families.

Equation (67) controls source coefficients uniformly over fields. It does not, by itself, provide the field derivatives in (7), a smooth healthy-boundary germ, or the affine Hessian condition. Those are the actual regular suppliers in `Rain.shoePay`, `Meadow.cashier`, `Trio.kinds`, `Marlin.reg_bison`, and the underlying stationary/connected-jet calculations. Their existence in the source must not be replaced by differentiating an absolute scalar majorant.

| Required input to this assembly | Actual source supplier | Status in this calculation |
|---|---|---|
| Early `p.Regular` and every ordered derivative | `Rain.shoePay`, `Rain.above`, `Rain.topped`, `Marlin.reg_bison`, with `Roof.Sheltered` | Exact output/hypotheses traced; deeper analytic estimates imported |
| Anchored early bound at `supportExponent+3` | `Rain.varnish`, purchased `terms.allot`, equation (64) | Addition and precise reserve reconstructed |
| Full early forced family and bound at `supportExponent+1` | `Rain.innings`, `Refrain.chargesOut`, `Opera.backing`, `Marlin.stakes` | Exact supplier chain and quoted fractions traced; physical charge production imported |
| Path and atom budgets | Actual `R.Bounds c σ C Λ` | All row species and fees retained in (29)–(36); underlying kernel construction imported |
| Physical packet charge | Actual `Cash.armK` and its packet-energy suppliers | Required explicitly; complementary packet-energy derivation addresses this input |
| All external-source coefficients | `Garden.field`, `Dreams.fair/fairs`, `Switch.Paid` | Full coefficient meaning retained; not promoted to field-jet regularity |
| Final full `Activities.Valid` | `Local.renew`, `Payments.tender`, `Ingredients.gates` | Full assembly and quantitative merger reconstructed |
| Exact unnormalized evaluator | `Local.raw_evaluator`, `Local.actual`, `Ingredients.unshifted`, `Rain.sprint` | Equations (13), (27), (48)–(52) reconstructed; physical atlas input traced |

The remaining analytic work is thus localized: reconstruct the physical early full-field derivative producer under the actual stationary, packet, and inherited-activity hypotheses, and then verify its use at each scheduled stage. Nothing here asserts that a dynamical Majorana field satisfies those hypotheses. The exact current achievement is the complete conditional next-activity assembly with all data and prices exposed.

## Source provenance and verification boundary

All paths below are relative to the pinned submission root. Exact declaration anchors and SHA256 digests are recorded in `source_manifest.json`; `verify_source_manifest.py` checks those files and anchors against **both** pinned copies and their original `SOURCES.sha256` inventories. Hash agreement and textual declaration checks do not constitute Lean kernel verification.

| Calculation | Source files and declarations |
|---|---|
| Full activity class | `YM/RG/Masks.lean`: `BudgetPoint`, `Regular`, `supBounds`, `UsesFinal`; `YM/RG/Activities.lean`: `RegularFamily`, `ForcedFamily`, `Moves`, `Valid` |
| Exact early contract/alphabet | `YM/AnalyticBridge/VERIFIED_RESET_STEP/Trays.lean`: `Local`, `incoming`, `soft`, `archive`, `loses`, `fill`, `Local.fittings` |
| Coefficient provenance | `YM/AnalyticBridge/VERIFIED_RESET_STEP/Projection.lean`: `coeff`, `coeff_diagonal`, `coeff_bound`, literal identifier `projection`; it is used only inside the exact addition/subtraction identity, with every residual retained |
| Local derivative/residual calculation | `Calculus.lean`, `Clover.lean`, `Lines.lean`, `Residual.lean`: `pairBill`, `counter_bill`, `counter_diag`, `payout`, `rebate`, `fault`, `splits`, `rebate_sup`, `fault_sup` |
| Support/row payments | `Geometry.lean`, `Quotes.lean`, `YM/Push/ABSOLUTE_SUMS/Footprint.lean`: `enlarge`, `enlarged_dist`, `rows`, `enlarging`, `assigned` |
| Actual regular/soft invoices | `Investor.lean`: `regularNeed`, `softNeed`, `Fees`, `Local.quote_family`, `Local.renew` |
| Distinct-address merger | `YM/Ovens/Coffee.lean`, `YM/Ac/Table.lean`, `YM/Ac/Tree.lean`, `YM/Work/H01.lean`, `H02.lean`, `H03.lean`, `YM/Progress/DIRECTED_RECIPE/Tender.lean`, `Batch.lean` |
| Full evaluator | `VERIFIED_RESET_STEP/Rewrites.lean`, `Channels.lean`, `Evaluation.lean`: `first_split`, `path_split`, `raw_evaluator`, `actual` |
| Stage prices | `Tables.lean`, `Currency.lean`, `Opening.lean`: `table`, `authorized`, `soft_table`, `cash`, `open_shop`, `now` |
| Actual physical offering | `YM/PhysicalNext/RG_NEXT_COMPLETE_REPEATABLE_NONLINEAR_STEP/Rain/{Inn,Innings,Mir,Glazing}.lean`: `shoePay`, `above`, `topped`, `innings`, `varnish`, `sprint`, `glazing` |
| External-source scope | `YM/MergeProof/{Switch,Garden,Dreams}.lean`: `Paid`, `Models.exact`, `field`, `fair`, `fairs` |

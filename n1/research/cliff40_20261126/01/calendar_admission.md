# An explicit delayed calendar for the literal composed bare supplier

Task `cliff40-01`, Issue 135. Human operator Li Botao; author ChatGPT, GPT-6 Astra Pro, `/root/odd_calendar`. Main input `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. This is a written conditional calendar-extension theorem. It constructs the numerical fields of October `Calendar.Fits` and admits the stated **bare** fermion supplier. It does not construct `BlockControl`, `Rep`, `Intake`, an interacting trajectory, or a later effective-operator gap. No Lean build is claimed.

## 1. Source contracts and parameter order

The exact public source is `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, under `submissions/openai-20261028/submission/`:

- `YM/RG/History.lean`, `Stage`, `Calendar.hatBeta/coverSize/threshold`, and every field of `Calendar.Fits`;
- `YM/Lattice/Scale.lean`, `Schedule.scale_succ`, `Schedule.Gentle`, `Schedule.side`;
- `YM/RG/Patch.lean`, `Patch.radius=(J+3)L`;
- `YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/IssuePlan.lean`, `Planning.exists_floors`, `Planning.waits`, `Purchase.consumes`.

First choose the source's pre-ratio stage data, including derivative order r, direction power q, support exponent kappa, and all width/path/drift/clip/column parameters. Their required monotonicities and positivity are hypotheses. Then choose the stagewise ratios. Only after those ratios and the other already purchased parameters are fixed are the coupling entrance thresholds enlarged. The finite transition maxima in `Planning.waits` allow precisely this order. This note does not alter any pre-ratio parameter to conceal a ratio-dependent cost.

Use the ratio-three-chain supplier from [composed_kernel_and_gap.md](composed_kernel_and_gap.md):

\[
 L=3^j,\qquad
 \gamma=\frac1{8jL^4(L-1)},\qquad
 \epsilon=\frac\gamma{608},\qquad
 s_0=\frac\gamma{1216},\qquad
 \rho=1-\frac{\gamma^2}{400}.                                 \tag{1}
\]

Here epsilon is the original-fine-oriented-link tube and `s_0` bounds the **sum** of ordered Lie-increment operator norms. The source's bare mass condition remains `|m|<=gamma`; the mass-zero bare input is a witness that this domain is nonempty. It is not a claim about the interacting critical mass.

Write `u=log(hat beta)`, so the source's geometric radius and threshold are exactly

\[
 B=\lceil u^2\rceil,\qquad
 t=\exp[-u/2+(\log u)^2],\qquad
 s=\left\lfloor\frac{2B+1}{4L}\right\rfloor.                    \tag{2}
\]

The letter s is the inherited grouping integer, not the gauge running slope.

## 2. Explicit entrances for the tube and the support reserve

For `u>=256`,

\[
 (\log u)^2\le u/4,\qquad t\le e^{-u/4},\qquad
 u^2\le B\le2u^2.                                           \tag{3}
\]

For the first inequality, at 256 use `log 2<1`; the derivative of `(log u)^2-u/4` is `2 log(u)/u-1/4<0` thereafter. The other two statements follow directly.

Choose an integer entrance U at least each of

\[
 256,\quad 2L,\quad256q^2,\quad
 8\left[2q+\log\frac{4\max(1,r)}\epsilon\right],\quad
 \sqrt{2L\left[1+\frac{400}{\gamma^2}(\kappa+6)\right]}.          \tag{4}
\]

For every `u>=U`, `B>=2L`, `s>=1`, and

\[
 \frac{\gamma^2s}{400}
 \ge\frac{\gamma^2}{400}\left(\frac{u^2}{2L}-1\right)
 \ge\kappa+6>\kappa+\log162.
\]

Consequently the actual inherited word-count price has a strict unused reserve:

\[
 81e^\kappa\rho^s
 \le81\exp(\kappa-\gamma^2s/400)<\tfrac12.                    \tag{5}
\]

This uses all 81 continuations per grouped word. No term of the inverse or original source polynomial is discarded.

For literal original-link directions with a polynomial bound on a radius-B collar, (3), `log u<=sqrt(u)` for `u>=1`, and `u>=256q^2` give

\[
 t(1+2B)^q
 \le e^{-u/4}5^qu^{2q}
 \le\exp[-u/8+2q]
 \le\frac{\epsilon}{4\max(1,r)}.                             \tag{6}
\]

Thus finitely many unit-coordinate Lie increments of the stated collar size fit the summed tube budget after the displayed color-normalization factor. More generally their actual cumulative operator norm must be at most `s_0`; (6) is only a sufficient numerical admission test. **Healthy small-plaquette bounds are not identified with distance from identity links.** The tube is around each compact background, including its holonomy.

## 3. The far source price can be paid without changing the kernel

For clarity, the exact inherited price from PR133 `open_covariance_supplier.md`, equations (13), (19), is carried here with its coordinate counts. At `F=I`, with finite retained radius h and bounded complete original source radii, the far family has price at most

\[
\begin{aligned}
 &\frac{81\gamma d_B^2s}{100}e^{2\kappa}
 \left(\frac{72}{L}h^2+\frac{12}{\sqrt L}h\sup_a\rho_a
                         +\frac12(\sup_a\rho_a)^2\right)
 \left[\sum_{k=0}^{r}\frac{(2k/s_0)^k}{k!}\right]\\
 &\qquad\times(2Ls+1)^{qr}3^{qr}(qr)!
 \frac{81e^\kappa\rho^s}{(1-81e^\kappa\rho^s)^{qr+1}},
 \qquad d_B=12(2Ls)^4 .                                     \tag{7}
\end{aligned}
\]

The k=0 summand is one. The full coefficient norm is a sum over all original and retained source coefficients outside the gauge supremum. The spin/color count `12` and its square are present. The source bracket comes from the actual `c_L^{-1}` in the complete kernel; the local quadratic contact and extensive scalar remain outside this far family. A nontrivial F pays its complete coefficient/support norm. This theorem assumes admitted incoming h and original source radii; it does not establish their physical transport through an interacting history.

Fix a strictly positive share delta at most one of the scalar allowance. Define the following explicit numerical prefactor only to display a closed entrance formula:

\[
\begin{aligned}
 \mathrm{farPrefactor}={}&\frac{944784\gamma}{100}
 e^{3\kappa+\gamma^2/400}
 2^{10+3qr}3^{qr}(qr)!\\
 &\times\left(\frac{72}{L}h^2+\frac{12}{\sqrt L}h\sup_a\rho_a
                         +\frac12(\sup_a\rho_a)^2\right)
 \left[\sum_{k=0}^{r}\frac{(2k/s_0)^k}{k!}\right].              \tag{8}
\end{aligned}
\]

If this prefactor is zero the far family is zero. Otherwise, under (5), (7) is bounded by

\[
 \mathrm{farPrefactor}\ u^{18+2qr}
 \exp\!\left[-\frac{\gamma^2u^2}{800L}\right].                 \tag{9}
\]

Indeed `d_B^2<=144B^8`, `s<=B`, `2Ls+1<=2B`, `B<=2u^2`, and

\[
 \frac{81e^\kappa\rho^s}{(1-81e^\kappa\rho^s)^{qr+1}}
 \le2^{qr+1}81e^{\kappa+\gamma^2/400}
          e^{-\gamma^2u^2/(800L)}.
\]

These are finite algebraic inequalities, retaining every displayed power of L, j, q and r. Enlarge U further to be at least

\[
 \frac{1600L}{\gamma^2}\left(\frac{191}{10}+2qr\right),
 \qquad
 \sqrt{\frac{1600L}{\gamma^2}
       \max\left(0,\log\frac{\mathrm{farPrefactor}}\delta\right)}.
                                                                    \tag{10}
\]

For all `u>=U`, half of `gamma^2u^2/(800L)` pays `(191/10+2qr)u`; the other half pays the nonnegative logarithm in (10). Since `log u<=u`, (9) is then at most

\[
 \delta e^{-11u/10}=\delta\,\hat\beta^{-11/10}
                    =\delta\,\hat g^{11/5}.                  \tag{11}
\]

This pays the bare far **preconditional** source family. The near family, full original-source radius transport, reweighted conditional gauge cumulants and generated effective input are separate tasks. Equations (4), (10) are explicit finite thresholds after fixing the ratio; no claim that an arbitrary pre-existing schedule pays them is made.

## 4. Constructing a nonempty changing calendar

The following construction proves that the numerical conditions just obtained are compatible with the exact October choice order, `stepSlow`, `deep`, `Gentle`, `logCost`, `driftSmall` and period geometry.

### 4.1 Pre-ratio choices, ratios and entries

Take any valid sequence of the source's `Stage` objects with monotone derivative orders, powers and support exponents, and any finite stagewise lower ratio requirements already purchased from the pure-gauge supplier. They are input data, chosen before the ratios. For each stage n at least four choose an integer exponent `j_n>=1`, nondecreasing in n, large enough that `L_n=3^{j_n}` satisfies those lower requirements and

\[
 \log L_n\ge n^2\,\mathrm{drift}_n,
\]
\[
 \log L_n\ge n^2
 \log\left(1+\mathrm{paths}_n+\mathrm{width}_n^{-1}
             +\mathrm{columns}_n+\mathrm{clip.relaxation}_n
             +\mathrm{supportExponent}_n\right).               \tag{12}
\]

An explicit choice is the maximum of the previous exponent, one, and the ceilings of the logarithms of the lower ratio bounds divided by `log 3`, and of the two right sides in (12) divided by `log 3`. No stage parameter depends on the ratio thereby chosen. Set `factor(n)=L_4` for `n<4` and `factor(n)=L_n` for `n>=4`, giving a monotone function on all natural numbers. The source kernel choices remain the already supplied valid kernel choices; this numerical construction does not replace their branching proofs.

For every stage and every allowed adjacent-stage transition, compute (4), (10) using the actual ratio and the prescribed source parameters. Take finite maxima over the relevant earlier/adjacent stages, and over the already purchased pure-gauge post-ratio coupling thresholds. Their exponentials give finite, positive, nondecreasing entrance thresholds `T_n`. Make every `T_n>=exp(256)`. The same finite-maximum operation is the one used by `Planning.waits`; it does not select a threshold after a volume, gauge configuration or warning set is observed.

Here `T_n` is a scalar entrance threshold, unrelated to the grouped matrix T in (25) of the companion proof. It is named only in this calendar construction.

### 4.2 Explicit delaying rule

Use the source's positive running constant `G.slopeConstant`. Set `bar>=T_4`, `J(0)=4`, and `scale(0)=0`. At level m let `n=J(m)`. Increment the stage by one exactly when both

\[
 \hat\beta(m)\ge T_{n+1},\qquad
 \mathrm{scale}(m)\ge(n+1)\log L_{n+1};                       \tag{13}
\]

otherwise keep the same stage. Define

\[
 \mathrm{block}(m)=L_{J(m+1)},\qquad
 \mathrm{scale}(m+1)=\mathrm{scale}(m)+\log\mathrm{block}(m),
\]
\[
 \hat\beta(m)=\bar\beta+G.\mathrm{slopeConstant}\,
                                  \mathrm{scale}(m).           \tag{14}
\]

These are precisely the source's `sameFactor`, `scale_succ` and `hatBeta` equations. Every current step satisfies the next stage's entrance threshold: by the test at a transition, or by the earlier entrance and monotonicity while remaining in a stage.

This recursion is not an informal eventual selection. If the stage is currently n and the next entrance has not occurred, r additional repeated blocks of ratio `L_n` suffice as soon as

\[
 r\ge\max\left(0,
 \frac{T_{n+1}-\hat\beta(m)}{G.\mathrm{slopeConstant}\log L_n},
 \frac{(n+1)\log L_{n+1}-\mathrm{scale}(m)}{\log L_n}\right).     \tag{15}
\]

The ceiling plus one is a finite waiting bound. Thus every stage is eventually reached, so `deep` holds. Monotonicity and `stepSlow` are immediate. From the first entrance to stage n at least five onward, (13) gives

\[
 \frac{\log\mathrm{block}(m)}{\mathrm{scale}(m)}
 \le\frac1{J(m+1)}.
\]

The right side tends to zero; this proves the exact `Schedule.Gentle` clause. The initial finite stage-four prefix has no effect on that limit. Choose `theta(n)=1/(n+1)`; it is positive, antitone and at most `1/n` for every stage used. The two remaining ratio-cost fields are exactly (12); stage order/power/exponent monotonicity is inherited from the pre-ratio input.

By construction every log coupling is at least 256. Hence `delayed` and `smallField` follow from (3), while (4)–(11) hold at the actual selected ratio and coupling. The input mass must still satisfy the explicit window (1); one may choose bare mass zero to witness the nonempty bare supplier domain, without identifying it with an interacting physical mass condition.

### 4.3 One period list for all levels

Let the source denominator be `denominator(m)=prod_{r<m}block(r)`, so `denominator(m)=exp(scale(m))>=3^m`. Choose

\[
 \mathrm{period}(0)=4\left\lceil25\max\left(
 9,\ 2(\log\bar\beta)^2+2
           +8\left(\frac{G.\mathrm{slopeConstant}}{\bar\beta}\right)^2
                         \right)\right\rceil,
\qquad
 \mathrm{period}(p)=\mathrm{period}(0)+4p.                     \tag{16}
\]

It is strictly increasing and every period is divisible by four. Since

\[
 \log\hat\beta(m)
 \le\log\bar\beta+
       \frac{G.\mathrm{slopeConstant}}{\bar\beta}\mathrm{scale}(m),
 \qquad x^2e^{-x}\le4\quad(x\ge0),
\]

we obtain, for every m and p,

\[
 \frac{100(B(m)+1)}{\mathrm{denominator}(m)}
 \le100\left[2(\log\bar\beta)^2+2
            +8\left(\frac{G.\mathrm{slopeConstant}}{\bar\beta}\right)^2\right]
 \le\mathrm{period}(p).                                      \tag{17}
\]

This proves `sizeT`. Also `J(m+1)<=m+5` and `(m+9)/3^m<=9`. With the exact patch radius `(J(m+1)+3)block(m)`,

\[
 \frac{100(\mathrm{patch.radius}+1)}{\mathrm{block}(m)}
 \le100(m+9)
 \le\mathrm{period}(p)\,\mathrm{denominator}(m),               \tag{18}
\]

which proves `fitsPatch`. Thus no level-dependent physical period is chosen afterward.

The final coarse centered geometry is exactly (2) of the companion proof. A coarse temporal edge uses the product of its L fine seam-decorated transports; going once around the coarse time circle traverses the fine time circle once and has spin-structure sign minus one. Odd blocking leaves the source's even, four-divisible periods intact. This proves compatibility of the geometry and thermal seam under the chosen block. It does not assert covariance under permutations that move the thermal axis; that is task 02.

## 5. A precise obstructed calendar: Gentle alone is insufficient

There are perfectly valid odd, growing, Gentle ratio sequences that fail the supplier. For a concrete one with `bar beta>1` and positive `G.slopeConstant`, take

\[
 J(m)=m+4,\qquad \mathrm{factor}(n)=3^{n^3},\qquad
 \mathrm{block}(m)=3^{(m+5)^3}.
\]

Then

\[
 \mathrm{scale}(m)=\log3
 \left[\left(\frac{(m+4)(m+5)}2\right)^2-100\right],
\]

so the ratio `log(block(m))/scale(m)` tends to zero by the displayed rational polynomial. Nevertheless, with `A=log(bar beta+G.slopeConstant log 3)` and `n=m+5`,

\[
 \hat\beta(m)\le(\bar\beta+G.\mathrm{slopeConstant}\log3)n^4,
 \quad B(m)\le2A^2+32n+1.
\]

For integer `n>=max(64,ceil(2A^2+1))`, this is strictly below `2n^2`, while `block(m)=3^{n^3}>=n^2`. Hence `B<2L`, the grouping integer in (2) is zero, and

\[
 81e^\kappa\rho^s=81e^\kappa>1.                               \tag{19}
\]

The failure is an exact failure of this grouped supplier's admission. It is not a theorem that the theory or every other localization method fails. Delaying stage changes as in (13), rather than relying on `Gentle`, repairs this obstruction.

## 6. What the calendar theorem does and does not settle

The literal route's composed kernel now has an exact complete source identity, a bare compact-field gap, a fine-link analytic tube and finite native-support prices at every **admitted bare** step of an explicit changing numerical calendar. All October numerical `Fits` fields have been paid, assuming valid pre-ratio Stage data and the finite pure-gauge supplier thresholds that the source purchases separately. The source's original normalization, all spins/colors/sources, contact matrix, scalar and antiperiodic seam are retained.

The same statement does not give `BlockControl` for the fermionic thermal representation, a full interacting `Rep/Intake` supplier, the physical source-radius norm, a later effective gap, or an all-depth tuned trajectory. In particular, collapsing a normalized chain avoids intermediate inverses for the **kernel identity**; it does not manufacture positive separately normalized bodies at each intermediate representation. These remain tasks 02, 03 and the subsequent interacting tasks. No whole C15 acceptance or score change follows from this packet.

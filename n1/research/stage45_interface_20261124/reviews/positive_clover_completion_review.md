# Independent review of the complete clover-channel positive reserve

**24 November 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, scope-review agent.**

Task:
[Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
the complementary interface registered under
[Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72#issuecomment-7151659336).
Input: a573a6a4aab8412655530317e6e4fae2dac7e617.
Reviewed author: background-locality agent. Reviewed proof:
[positive_clover_completion.md](../background/positive_clover_completion.md).
This is a separately attributed AI review, not external human
refereeing or formal verification.

## 1. Exact coefficients, signs and the compact identity

The absorbed coefficient is extracted from the actual output minus
the chosen reference. This subtraction is necessary: the extraction
of the full logarithm already contains its reference contribution.
The prescription is linear and uses the same finite-volume basis on
both arguments, including dependent small-volume labels.

The anti-Hermitian clover convention gives
\(F_p^{\rm clover}=iG_p\). Therefore the residual logarithm
\(c_{pq}\operatorname{Tr}(F_pF_q)\) is absorbed into the action
with exactly \(+\lambda_{pq}\operatorname{Tr}(G_pG_q)\), where
\(\lambda_{pq}=g^2c_{pq}\). The real-sign restriction is explicit;
unabsorbed complex parts retain their original interaction signs.

For one full SU(2) leaf, its characteristic identity gives
\(\operatorname{Tr}A^2=2(1-w^2)\). The Wilson remainder is
\(4(1-w)-2(1-w^2)=2(1-w)^2\). For four arbitrary Hermitian
leaves, trace cyclicity gives the variance identity with coefficient
\(1/16\) for unordered pairs. No pair of leaf matrices is required
to commute. Periodic translations preserve the four labelled-leaf
multiplicity even when some leaves coincide.

Consequently the displayed Wilson-minus-clover decomposition is exact
on every real compact field. Completing each off-diagonal channel by
its signed square gives precisely the row deficit in equation (9).
The remaining Wilson coefficient is \(c/2-\rho_{\rm clover}\).
The condition \(\rho_{\rm clover}\le c/4\) therefore leaves
\((c/4)S_W\). It permits all 21 real signs while keeping the
original density and every other source/interaction term unchanged.

## 2. Complete word, footprint and moment constants

I checked the absolute word budgets and their root placements.
The four maximum site/link counts are
\[
                       4/4,\quad7/8,\quad9/12,\quad17/24.
\]
Their integrated real-coordinate counts are \(12,24,36,72\).
The rooted coefficient multipliers in equation (14) are
\[
 24\cdot8=192,\quad252/2=126,\quad9\cdot2=18,\quad17\cdot4=68.
\]
The zero-radius positive-list budget is therefore the stated
\({\cal P}_{\rm clover}\), without cancellation between atoms.

The square-root moment must be computed on the positive atom list,
not by taking a square root of a total norm. Equation (17) does
this correctly:
\[
 24\cdot13=312,\quad252\cdot25=6300,\quad
 9\cdot37=333,\quad2\cdot17\cdot73=2482.
\]
The exponential factors pay the complete loop length and support
cardinality. Periodic identifications can only reduce distinct
footprint sizes; the original labelled multiplicities remain.

## 3. Fixed-real staircase centering and cut stability

The physical compact identity is applied before making the atoms
relative. This order is essential: relative leaves with different
basepoints are not automatically conjugates of the same relative
plaquette. Each resulting relative square is nevertheless individually
nonnegative and vanishes to first order at the fixed staircase.

The background holonomy inserted into each leaf is within the stated
curvature bound of identity, up to a fixed unitary conjugation.
The source's two-insertion Taylor argument therefore applies to each
actual word. With fine length at most eight, its coefficient
\(\ell_i^2/4\) is at most 16. Summing the new word list gives
\(16{\cal P}_{\rm clover}\delta\). The removed Wilson term has
word coefficient \(4\rho_{\rm clover}\), length four and at most
24 root placements, giving
\[
       24\cdot(4^2/4)\cdot4\rho_{\rm clover}\delta
                    =384\rho_{\rm clover}\delta.
\]
Thus equation (19) is a sufficient finite-list energy constant.

The filling reserve is linear in the remaining Wilson coefficient.
After compensation, the stated curvature restriction retains
\(h_{\rm rel,new}\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2\).
Its Hessian at zero is exactly \(h_{\rm rel,new}/2\), yielding
\[
 h_{\rm new}=\frac{c-2\rho_{\rm clover}}{13632}
                                           \ge\frac c{27264}.
\]
All constant and homogeneous linear terms remain in the equality.
Their cancellation is allowed only for the actual full stationary
action.

## 4. The moment correction required during review

The old exact atom list cannot simply be reused: decreasing the
filling coefficient increases the complementary kernel coefficient,
and the on-site bracket must subtract the enlarged compensating
quadratic. The reviewed revision now addresses both changes.

In equation (24), \({\cal M}_{\rm old}\) explicitly means the
conservative source equations (15) and (16), not an arbitrary smaller
old-list norm. Both new split coefficients lie in \([0,1]\), so the
two filling/kernel budgets remain inside its 10000 allowance.
The total negative quadratic row is at most
\(h_{\rm rel,new}/\pi^2\). The complete per-cell budget is bounded
by
\[
 \frac{972h_{\rm rel,new}s_0^2}{\pi^2}
                    \le\frac{972c}{6816\pi^2}<1,
\]
and the original final two pays both signs.

For an added atom, the relative budget is its word budget, the
centered error costs at most twice that budget, and its quadratic
compensation costs at most 16 times its coordinate count.
Consequently
\[
                   1+\sqrt{2+16D_i}
                         \le1+\sqrt{1154}<35.
\]
The removed Wilson error costs
\((2+4\cdot12)4\rho_{\rm clover}=200\rho_{\rm clover}\).
Its 24 placements and 13-coordinate factor give the final
\(312\sqrt{200\rho_{\rm clover}}e^{3s_0+8a}\).
These checks prove the revised moment bound.

The on-site regrouping in this argument is valid with the background
held fixed: its compensating coefficients are then numbers. This does
not remove their background dependence when a coarse-analytic norm
is later required. The proof explicitly leaves that complete
composition and its enlarged supports unproved.

With the established precision hypothesis, equation (25) is the
source's weak-energy allocation using this actual moment. The
simultaneous row, trace and full exponential bounds in (26) follow
without independent weak envelopes.

## 5. Independent finite replay

I inspected and replayed
[verify_positive_clover_completion.py](../background/verify_positive_clover_completion.py).
The program uses exact integer and rational quaternion arithmetic.
Its write operation was intercepted during review, and the resulting
certificate text was byte-identical to the author's existing
[certificate](../background/positive_clover_completion_certificate.json).
No author file was changed by the replay.

All 144 signed completion cases passed: 42 single-channel endpoint
patterns and six dense all-channel patterns on each of the periods
one, two and three. All three controls contain noncommuting links.
The geometry maxima, labelled leaf multiplicity four, local variance
identities, whole Wilson-minus-clover identity and retained
quarter-Wilson reserve all passed exactly.

The finite program checks these algebraic and geometric statements.
It does not verify the unknown physical running coefficients, coarse
stationary composition, source normalization or next-input closure.

## Verdict

**Accepted at its stated compact-algebra and fixed-real-background
scope after the explicit moment correction.** The result supplies a
usable positive reference reserve for all 21 real extracted channels
once their actual residual coefficients satisfy its bound. It does
not derive that bound from the full output, substitute a fixed-real
moment for a complete coarse-analytic one, or complete C15.
No additional milestone credit follows from this result.

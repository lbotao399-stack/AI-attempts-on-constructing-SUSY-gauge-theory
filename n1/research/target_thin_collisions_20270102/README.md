# A specified near pair in the original occupation law

At a fixed physical period choose any fixed collision radius \(h>0\). A finite number \(M\) of patches covers the torus. At every fixed order \(j>M\), all the mass coefficient is controlled by looking for proximity in positions **one and two alone**, with multiplier \(\binom{M+1}{2}\) independent of \(j\). The other \(j-2\) positions are still summed with this pair under the same law.

[Proof](PROOF.md) · [Array theorem](TargetThinCollisions/Application.lean) · [Joint import](CheckThinCollisions.lean) · [Reproduction](RECEIPT.md) · [Inputs](upstream.tsv) · [Axioms](axioms.json)

## Measurements

Take \(N=K(m,n)\to\infty\), \(d=p_m>0\), \(a=d/N\), the given \(\beta_{mn}\) and cutoff \(c\). Write \(R_N\) for the original normalized centered mass polynomial `nativePoly N β c true`. A slot has a site, one of three colors and one of two chiralities. For an ordered list of distinct slots \(v=(v_i)_{i=1}^j\), let \(w(v)\) be the normalized reading of their centered complete spin pairs. This is nonnegative. Define
\[
 P_{j,h}=\sum_{\substack{v\ \mathrm{injective}\\
                  \mathrm{dist}_d(x_{v_1},x_{v_2})<h}} w(v).
\]
Here the distance is periodic, and the sites \(x\) are in physical units. Different slots at the same site are allowed. No spectator is resampled and there is one original vacuum divisor.

[The finite bound](TargetThinCollisions/High.lean) for \(j>M\) is
\[
 0\le P_{j,h}\le j!\,[t^j]R_N(t)
       \le \binom{M+1}{2} P_{j,h}.
\]
Use the finite tiled partition at scale \(h/13\) for \(M\). Its size depends on \(d,h\) alone. The proof does not take \(h\) to zero.

## Two ways to handle the low orders

Call a sequence slow when for every \(\epsilon>0\) its norm is eventually at most \(\exp(\epsilon N)\). The following criteria refer to all fixed orders separately.

* [price_criterion and prefix_test](TargetThinCollisions/Hybrid.lean) require slow scalar coefficients through order \(M\), or a single centered-list bound through length \(2M\), and a slow upper bound on \(P_{j,h}\) at every higher fixed order. Either test is equivalent to the absolute centered-list estimates at all fixed lengths. This uses no prior estimate for separated words and no inverse for the fitted bilinear block.
* If separated words are already bounded and the bilinear block has slowly growing recovering rows, [reduce_all](TargetThinCollisions/Criterion.lean) gives another equivalent test. It only asks for \(P_{j,h_j}\) at \(j\ge2\), allowing a different fixed \(h_j>0\) for each order. [estimate](TargetThinCollisions/Estimate.lean) gives a common finite-cutoff bound over the recovering rows.

## Connection to construction

[comparison](TargetThinCollisions/Application.lean) uses the first criterion on a single `OneArray`. It gives equivalence of boundedness for separated words and for their sufficiently large fixed projections. It also gives equivalence of convergence to the **same prescribed readings along the same subsequence**. Projection thresholds may depend on the period and word.

The physical estimates on the low coefficients and on the specified pair remain to be supplied. The result also retains the bare presentation, local span, slow fitted entries and observations, grid growth, positive periods and the cofinal subsequence. Constructing this data and proving the interacting estimates are outside this packet. No score changes are proposed.

Research contribution by Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra and Gemini Neon research cross-checks on public inputs.

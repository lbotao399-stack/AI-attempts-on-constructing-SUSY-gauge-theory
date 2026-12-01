# Review of the complete positive rough-diagonal reference

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Derivation and coefficient proof: separate source agent.
The reviewer proposed the rough-diagonal construction and separately
checked the source agent's complete derivation. This is an internal
AI mathematical review, not external human refereeing.

**Accepted as a deterministic full-field reference comparison.**
Its compact-probability application remains conditional on the
explicit charge for the same positive auxiliary scalar weight.

Reviewed proof:
[positive_rough_diagonal_reference.md](../sources/positive_rough_diagonal_reference.md).
The companion good-compression and exact rough-polynomial inputs
were separately checked in
[collared_berezin_review.md](collared_berezin_review.md).
The publication manifest pins all final bytes.

## 1. Full accretivity and Pfaffian orientation

For the actual full matrix, the hypotheses are
\(\operatorname{Re}\mathcal A_G\ge cI\) and
\(\|\mathcal A\|\le H\), on the already specified common complex
domain with cut geometry frozen. Adding
\(\mu=H+2H^2/c+c\) on every original rough-site coordinate gives
\[
\begin{split}
\operatorname{Re}\langle(u,v),\mathcal A_+(u,v)\rangle
&\ge c\|u\|^2-2H\|u\|\|v\|+(\mu-H)\|v\|^2\\
&\ge(c/2)\|u\|^2+c\|v\|^2.
\end{split}
\]
The complete original crossing blocks remain. The charge-compatible
skewness and real adjoint structure persist. The accretive real
homotopy from the identity gives a nonvanishing oriented auxiliary
Pfaffian with positive sign.

For \(u=-\mathcal A_G^{-1}\mathcal A_{GD}v\), the first component
of \(\mathcal A_+(u,v)\) vanishes. Its full Schur matrix therefore
has real part at least \(cI\). The exact block Pfaffian identity,
with complete-site ordering, gives
\[
 \left|\frac{p_G}{p_+}\right|\le c^{-6N_D}.
\]
The exponent counts precisely the \(12N_D\) original rough
Majorana coordinates. No physical rough Pfaffian is inverted, and
there is no cost proportional to the exterior good volume.

## 2. Complete coefficients and supports

The interpolation from \(\operatorname{diag}(\mathcal A_G,I_D)\)
to \(\mathcal A_+\) has the same accretivity margin \(c/2\).
Its complete length-weighted row and column budget is bounded by
\(H+\mu+1\). Substituting these constants into the explicitly
constructed coefficientwise inverse is legitimate: the interpolation
only multiplies existing path atoms by numbers between zero and one
and adds on-site scalar entries.

The derivative matrix has a rough endpoint in every nonzero entry.
In the exact formula
\[
 \log(p_G/p_+)
 =-\frac12\int_0^1
   \operatorname{Tr}(\mathcal A_t^{-1}\partial_t\mathcal A_t)\,dt,
\]
the two possible endpoint charges give at most \(24N_D\)
scalar rows before the factor one half. Hence
\[
 \|\log(p_G/p_+)\|_{\rm coefficient}
 \le12N_D\Lambda_{+,{\rm row}}B_+,
 \qquad
 \|p_G/p_+\|_{\rm coefficient}
 \le\exp(12N_D\Lambda_{+,{\rm row}}B_+).
\]
The trace root can lie in either full factor. The stated rooted
product bound retains both possibilities. Each inverse chain and
derivative atom meets at its actual endpoints, so its connected
support includes the entire chain and all gauge arguments.

The proof distinguishes this fixed-geometry analytic statement
from physical sharp membership factors. The latter read the full
collar. I requested the predicate-length and final-root counting
clarifications now in equations (24a) and (26a)–(26b).
The actual interlevel predicate compares one edge with three
straight edges; its lifted length is \(2\cdot3^{t+1}\le2L\).
It is distinct from the longer pair of full history-average words.
The displayed enlarged support bound and reduced exponent retain
all membership footprints and interlevel connectors.

The final-root estimate is derived anew from the enlarged anchored
\(4a_{\rm cut}\) norm. The unused factor
\(e^{2a_{\rm cut}|Z|}\) pays the distance from anchor to root.
Thus its geometric sum is valid without omitting a root-incidence
factor. Directly converting a previously rooted bound instead
would require the separate \(K_{\rm cut}\) factor, as stated.

## 3. Exact compensation and complete sources

Before any compact integration,
\[
 e^{-\lambda^TC\mathcal A\lambda/2}
 =
 e^{-\lambda^TC\mathcal A_+\lambda/2}
 e^{\mu\lambda_D^TC_D\lambda_D/2}.
\]
Every source and interaction multiplies this identity unchanged.
The charge convention has six unit-modulus pairings per site, so
the complete compensation norm is exactly
\((1+\mu h^2)^{6N_D}\).

The alternative good-first identity retains its negative left-source
contact, full translated interaction, unnormalized rough polynomial
and the scalar ratio \(p_G/p_+\). These two organizations are
equivalent; the proof correctly does not charge both compensations
twice. Singular physical matrices remain in the exact finite
Grassmann polynomial.

## 4. Independent exact replay

    python3 -I -B n1/research/stage45_20261124/energy_continuation/sources/verify_positive_rough_reference.py

The reviewer inspected and executed the script. It preserves all
six fields and six sources of its declared finite test algebra.
For physical Pfaffians
\(-41/2,\ 0,\ 5/2\), the corresponding positive auxiliary Pfaffians
are \(1735/4,\ 1817/4,\ 1827/4\).
All six complete source-polynomial comparisons passed, with and
without the full interacting polynomial. The singular example
retains its zero empty coefficient, nonzero complementary minors
and unit fully saturated coefficient.

Exact rational Schur positivity, the full determinant identity and
the half-trace logarithmic derivative also passed at the four
stated interpolation parameters. These are finite algebra checks.
Uniform analytic coefficient bounds are supplied by the written
argument reviewed in Sections 1–2.

## 5. Unresolved physical inputs

The positivity of \(p_+\) does not prove the needed compact-core
probability under the gauge weight containing that same \(p_+\).
Its displayed rough-root estimate is conditional on that probability.
A later good-Gaussian radius, the complete original source dictionary,
the transported bare-mass family and the physical signed normalizer
also retain their stated obligations.

The comparison closes a local exterior-Pfaffian cost. It does not
complete B08, C14 or C15 and supplies no additional score.

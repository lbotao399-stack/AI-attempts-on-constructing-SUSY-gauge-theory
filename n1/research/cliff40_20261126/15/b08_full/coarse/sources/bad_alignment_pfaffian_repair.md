# Paying coarse misalignment with complete inverse-free Pfaffian coefficients

Author: ChatGPT, GPT-6 Astra Pro, direct Ward agent, for Li Botao.  
25 November 2026, America/Los_Angeles. B08; Cliff40-14/15.  
Scientific input: main d7bd2c16ec772371aa3fbef24efab61c61e97b0a,
PR167 a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb, and the unchanged
October source b379615f559643d30b49fb2e05e1efb83d755fc8.

## 1. Result and scope

This note proves a finite-rank, inverse-free bound for **every** coefficient
of the actual two-step source polynomial, including the original sources,
all retained fermions, and the retained-fermion contact. It then integrates
the bad-link contribution under the exact first October kernel. At fixed
terminal gauge field it also pays the change of the **second** October
kernel, including every branch/tag and its normalization.

For a repaired full joint matrix with accretive gap \(1/72\), changing
\(s\) intermediate links costs at most
\[
                         73^{12s}.                         \tag{1}
\]
There is no exterior-volume factor in this coefficient comparison. The
unrepaired joint matrix may be singular. A finite-volume positivity bound
follows when the explicit bad-link generating function is less than two.

The all-good gap is imported from the actual alignment domain in
[actual_kernel_alignment.md](actual_kernel_alignment.md), using the
complete joint matrix and neighborhood of [Alignment]. The fine-field
complement of that domain remains integrated and unpaid. The condition
on the generating function below has not been verified on the prescribed
growing blocking history. This is a proved supplier, not a proof of B08,
a physical Ward denominator, or a score change.

## 2. The unchanged complete polynomial

Use the source notation of [Alignment, equations (2), (4), (18)–(20)]:
the original field is \(\lambda\), the intermediate field is \(\chi_1\),
the complete retained field is \(\chi_2\), and
\[
\begin{gathered}
 z=(\lambda,\chi_1),\qquad C_{01}=C_0\oplus C_1,\qquad
 \widetilde F=(F,0),\qquad B=(0,Q_2),\\
 \mathcal L(U,V)=
 \begin{pmatrix}
 D_W(m;U)+Q_1^\dagger Q_1&-\sqrt3Q_1^\dagger\\
 -\sqrt3Q_1&3I+Q_2(V)^\dagger Q_2(V)
 \end{pmatrix}.
\end{gathered}                                                  \tag{2}
\]
Every spinor and all three adjoint colors remain. Both \(Q_1,Q_2\) are
the actual centered normalized maps, of operator norm at most one.
The charge matrices are unitary antisymmetric matrices in the inherited
spin frame. The original source rows are exactly \(F\), without a
replacement or a change of source normalization.

At each pair of compact fields define the complete finite polynomial
directly by the original Berezin integral
\[
\begin{split}
\mathcal P_V(\chi_2,\eta)
={}&3^{-6(V_1+V_2)}
 e^{-3\chi_2^TC_2\chi_2/2}\\
&\quad\cdot
 \int d_{C_{01}}z\,
 e^{-z^TC_{01}\mathcal L(U,V)z/2+
       \sqrt3\chi_2^TC_2B(V)z+\eta^T\widetilde Fz}.
\end{split}                                                    \tag{3}
\]
Here \(V_1,V_2\) in volume exponents are the site counts, as in the source.
The retained and original odd source generators are placed in their
original specified order. Equation (3), rather than a background inverse,
defines the polynomial also at every lifted zero. All generated
interactions are present after the compact gauge integration of (3).

The empty coefficient is
\[
3^{-6(V_1+V_2)}
 \frac{\operatorname{Pf}(C_{01}\mathcal L(U,V))}
      {\operatorname{Pf}(C_{01})}.                            \tag{4}
\]
For a good repaired field \(\widetilde V\), assume
\(\operatorname{Re}\mathcal L(U,\widetilde V)\ge\gamma I\),
where \(0<\gamma\le1\), and use the inherited charge-compatible homotopy.
Then (4) at \(\widetilde V\) is strictly positive. Its exact value, including
the displayed kernel scalars, is the comparison factor below; it is not
replaced by a determinant square root.

For a coefficient of total external degree \(2k\), multiply one factor
\(\|F_{\alpha,\cdot}\|_2\) for every original generator \(\eta_\alpha\)
and one factor \(\sqrt6\) for every retained generator of \(\chi_2\).
Call this explicitly specified product its row budget. The factor
\(\sqrt6\), derived below, includes the varying \(B(V)\) and the retained
quadratic contact.

## 3. A full Pfaffian-minor estimate that survives a zero

First recall the following finite-dimensional bound. If a complex
antisymmetric covariance has operator norm at most \(\gamma^{-1}\), and
\(2j\) linear rows are inserted, then the absolute value of their
normalized Gaussian moment is at most
\[
            \gamma^{-j}\prod_{\ell=1}^{2j}\|\text{row}_\ell\|_2.
                                                                  \tag{5}
\]
To check it without a pairing factorial, place the rows in a matrix \(R\).
If they are linearly dependent, both their exterior product and its
Gaussian moment vanish. Otherwise write
\(R=(RR^\dagger)^{1/2}W\), with \(WW^\dagger=I\).
The row covariance \(W A^{-1}W^T\) has norm at most
\(\gamma^{-1}\). The Pfaffian transformation formula and
\(|\operatorname{Pf}H|^2=|\det H|\) give
\[
|\operatorname{Pf}(RA^{-1}R^T)|
 \le \det(RR^\dagger)^{1/2}\gamma^{-j}
 \le\gamma^{-j}\prod_\ell\|\text{row}_\ell\|_2 .
\]
This is an estimate of a moment of the entire Gaussian. It deletes no
physical field or mode.

Let
\[
\Delta\mathcal L=\mathcal L(U,V)-\mathcal L(U,\widetilde V).
\]
The perturbation \(C_{01}\Delta\mathcal L\) is complex antisymmetric. Its
unitary congruence form has \(r\) antisymmetric two-by-two blocks with
nonnegative entries \(\sigma_1,\ldots,\sigma_r\); these are its paired
singular values. This is the full skew congruence decomposition
[Youla], not a spectral restriction of the original integral.
Writing its orthonormal column pairs as \(u_{2j-1},u_{2j}\), the exact
exterior exponential is
\[
e^{-z^TC_{01}\Delta\mathcal Lz/2}
 =\prod_{j=1}^{r}
  \left[1-\sigma_j(u_{2j-1}^Tz)(u_{2j}^Tz)\right].
                                                                  \tag{6}
\]
Every subset of these \(r\) factors is retained.

The source rows in (3) are evaluated at the **unrepaired** \(V\).
In particular, \(B(V)\) is not replaced by \(B(\widetilde V)\).
To include the retained contact, use the algebraic block covariance
\[
 \operatorname{diag}\!\left(
 -(C_{01}\mathcal L(U,\widetilde V))^{-1},-C_2\right).
                                                                  \tag{7}
\]
The minus sign in the first block is the original left-ordered source
convention. Quadratic inserted rows carry the signs of (6); all these
signs have modulus one in (5). The second block implements
\(e^{-3\chi_2^TC_2\chi_2/2}\). This block notation is an identity for its
source contractions; no new physical integration is made.
An original source row is \((\widetilde F_{\alpha,\cdot},0)\).
A retained row consists of its actual \(\sqrt3 C_2B(V)\) row and its
\(\sqrt3\) coordinate row in the second block. Its norm is at most
\[
                  \sqrt{3\|C_2B(V)\|^2+3}\le\sqrt6.             \tag{8}
\]
The norm in (7) is at most \(\gamma^{-1}\).

Apply (5) to every term of (6), together with the full chosen source
coefficient, and sum all subsets. The exact result is
\[
\boxed{
 |[\text{chosen }2k\text{ generators}]\mathcal P_V|
 \le [1]\mathcal P_{\widetilde V}\,
       \gamma^{-k}\,(\text{row budget})
       \prod_{j=1}^{r}(1+\sigma_j/\gamma).
 }                                                               \tag{9}
\]
This proof never inverts \(\mathcal L(U,V)\). It therefore includes all
singular strata demonstrated in PR167.

## 4. The actual rank per repaired intermediate link

Let \(V,\widetilde V\) differ on \(s\) positive intermediate bonds. The
centered shortest paths defining \(Q_2\) stay inside their disjoint
three-cells. A changed bond can affect the row belonging to at most one
cell. Each such row has the complete \(3\cdot4=12\) color-spin dimensions.
Thus
\[
 \operatorname{rank}(Q_2(V)-Q_2(\widetilde V))\le12s.             \tag{10}
\]
A bond unused by these paths contributes zero. Seams carry their
unchanged real sign and do not increase the count.

Only the lower diagonal block of (2) changes. The exact identity
\[
Q_2(V)^\dagger Q_2(V)-Q_2(\widetilde V)^\dagger Q_2(\widetilde V)
 =Q_2(V)^\dagger[Q_2(V)-Q_2(\widetilde V)]
  +[Q_2(V)^\dagger-Q_2(\widetilde V)^\dagger]Q_2(\widetilde V)
\]
gives rank at most \(24s\). Both \(Q_2^\dagger Q_2\) are positive
contractions, so
\[
 \operatorname{rank}\Delta\mathcal L\le24s,\qquad
 \|\Delta\mathcal L\|\le1.                                    \tag{11}
\]
Since multiplication by \(C_{01}\) preserves singular values, (9) becomes
\[
\boxed{
 |[\text{chosen }2k\text{ generators}]\mathcal P_V|
 \le [1]\mathcal P_{\widetilde V}\,
       \gamma^{-k}(\text{row budget})
       (1+\gamma^{-1})^{12s}.
 }                                                               \tag{12}
\]
For \(\gamma=1/72\), this is exactly (1). A support dimension of \(972s\)
is unnecessary; the actual change of the map has rank at most \(12s\).

## 5. Complete bare-mass marks

The original bare mass appears only in the original fine diagonal block:
\(\partial_m\mathcal L=I\oplus0\), with rank \(12V_0\).
The original rows \(F,B\) do not depend explicitly on this mass.
The unitary skew form of \(C_0\) has \(6V_0\) singular-value pairs, all one.
Its terminating mass exponential, together with (6), gives for every
integer \(0\le q\le6V_0\)
\[
\boxed{
 |[\text{chosen }2k\text{ generators}]\partial_m^q\mathcal P_V|
 \le [1]\mathcal P_{\widetilde V}\,
       q!\binom{6V_0}{q}\,
       \gamma^{-k-q}(\text{row budget})
       (1+\gamma^{-1})^{12s}.
 }                                                               \tag{13}
\]
For \(q>6V_0\) the derivative is zero. The \(q=1\) factor is exactly
\(6V_0/\gamma\). This is the complete integrated mass insertion,
including all coincidence terms and saturation coefficients; no
resolvent or logarithmic score is used at the unrepaired field.
The comparison field is frozen at the mass where the derivative is
evaluated, which is the correct coefficientwise Taylor calculation.


### 5.1 Canonical and hopping source conventions

Equation (13) uses the **original canonical** fields and mass-independent
Ward sources of [Coupled, section 1]. This is also the canonical convention
in [Compatibility, equations (1)–(2)]. For a mass-dependent source row,
differentiate that row as well: if the chosen coefficient uses \(r\)
original rows, its \(q\)-th derivative is the sum over
\(q_0+\cdots+q_r=q\), with exact factor
\[
 \frac{q!}{q_0!q_1!\cdots q_r!},
\]
of the fixed-row Gaussian derivative of order \(q_0\), with each selected
row \(F_{\alpha_i,\cdot}\) replaced by
\(\partial_m^{q_i}F_{\alpha_i,\cdot}\). Apply (13) term by term with those
actual row norms. This statement includes gauge-dependent rows; no gauge
integration or row differentiation is interchanged without the finite
cutoff hypotheses already used here.

The hopping convention is a separate exact change of variables:
\[
 \lambda=\sqrt{2\kappa}\,\chi_{\rm hopping},\qquad
 2\kappa=(m+4)^{-1}.
\]
For a coefficient containing \(r\) original hopping-source generators
(and any unchanged retained-source generators), [Compatibility] gives
\[
 [\text{coefficient}]\mathcal P_{\rm hopping}
  =(m+4)^{r/2-6V_0}[\text{coefficient}]\mathcal P .             \tag{13a}
\]
Consequently its complete derivative is
\[
\begin{split}
 \partial_m^q[\text{coefficient}]\mathcal P_{\rm hopping}
 =\sum_{j=0}^{q}\binom qj
 &\left[\prod_{h=0}^{q-j-1}
       \left(\frac r2-6V_0-h\right)\right]\\
 &\cdot(m+4)^{r/2-6V_0-q+j}
   \partial_m^j[\text{coefficient}]\mathcal P .
\end{split}                                                    \tag{13b}
\]
The empty product is one. Only the fixed-row canonical coefficient has
the degree cutoff used in (13); its \(j>6V_0\) terms vanish.
The complete hopping expression need not have that degree cutoff.
The same dictionary gives
\(Z_{\rm hopping}=(m+4)^{-6V_0}Z_m\).
A canonical physical insertion must also carry its
\(\sqrt{2\kappa}\) factor for every original field when represented in
hopping variables. With those factors included, the normalized
canonical Ward correlation is unchanged. No hopping prefactor is
silently assigned to the original PR75 condition.

## 6. Exact repair under the first October kernel

Fix the original fine field and one original first-step tag.
Conditional on these data, the actual noise in Block.lean is the product
of the independently normalized bond laws
\[
\frac{\exp[-\beta_1\,\mathrm{penalty}_1\,
       \mathrm{price}(V_b\mathrm{prediction}_b^{-1})]}
 {\mathrm{penaltyZ}(\beta_1)}\,dV_b .                           \tag{14}
\]
Every original first-step likelihood tag will be summed afterwards.
For the same adjoint or fundamental noise threshold on each bond, Haar
translation invariance gives a common bad probability \(p<1\).
Write \(n\) for the number of intermediate positive bonds; \(n=4V_1\).
The companion alignment note provides the exact \(SU(2)\) integral for
\(p\) and its explicit cap bound.

Conditional on a given bad-bond set, retain all good bonds and replace
each bad bond by an independent draw from its **own exact good
conditional law**. The repaired field has the product all-good law.
It is independent of the bad-bond set, although the original
Pfaffian-tilted law is not a product. This statement is proved before
any fermionic weighting and does not assert independence after tilting.

Assume every resulting all-good field has the declared joint gap
\(\gamma\). Let a further nonnegative weight \(w(V)\) obey
\[
                 w(V)\le a^s w(\widetilde V)                 \tag{15}
\]
for every such \(s\)-bond repair, with \(a\ge1\).
For no further weight take \(a=1\). Section 7 proves an actual choice for
the second October kernel at fixed final gauge field.

Put \(b=a(1+\gamma^{-1})^{12}\), and let \(A\) be the positive all-good
conditional mean of \(w(\widetilde V)[1]\mathcal P_{\widetilde V}\).
The joint law just constructed and (12) give the exact finite bounds
\[
\begin{aligned}
 |[\text{chosen }2k\text{ generators}]
    \,\mathbb E_{\rm all}[w(V)\mathcal P_V]|
 &\le A\,\gamma^{-k}(\text{row budget})(1-p+pb)^n,\\
 |[\text{chosen }2k\text{ generators}]
    \,\mathbb E_{\rm bad}[w(V)\mathcal P_V]|
 &\le A\,\gamma^{-k}(\text{row budget})
       \big[(1-p+pb)^n-(1-p)^n\big],\\
 [1]\,\mathbb E_{\rm all}[w(V)\mathcal P_V]
 &\ge A\big[2(1-p)^n-(1-p+pb)^n\big].
\end{aligned}                                                   \tag{16}
\]
The second expectation means the unnormalized contribution of the
event that at least one bond is bad. Its entire original integrand
remains. The last inequality uses positivity only on the all-good
event and subtracts the proven absolute bad contribution; the sign of
the bad contribution is not assigned.

Define the explicit generating-function ratio
\[
                   \left(1+\frac{pb}{1-p}\right)^n.           \tag{17}
\]
If (17) is less than two, the actual signed scalar in (16) is positive.
The complete source coefficient divided by that same scalar is at most
\[
 \boxed{\quad
 \gamma^{-k}(\text{row budget})\,
 \frac{(1+pb/(1-p))^n}{\,2-(1+pb/(1-p))^n\,}.
 \quad}                                                        \tag{18}
\]
The bad part alone has the numerator
\((1+pb/(1-p))^n-1\). The exact sufficient condition is
\[
              p<
 \frac{2^{1/n}-1}{b+2^{1/n}-1}.                                \tag{19}
\]
Equations (13) and (16) also give every unnormalized mass derivative,
with the additional factor \(q!\binom{6V_0}{q}\gamma^{-q}\).

These estimates survive summing every first-step likelihood and
integrating any positive fine-field weight on a domain where their
constants hold uniformly. They do not apply automatically to the
unpaid fine-field complement.

## 7. The second kernel at fixed terminal gauge field

The extra weight in the actual two-step density is
\(w(V)=K^{\rm g}_{\beta_2}(V,V_2)\), with \(V_2\) fixed.
Ignoring this factor would incorrectly transfer the independent first
noise law to a conditional two-step law. It can instead be compared
locally from the actual definitions.

Let \(\mathrm{radius}_2=(J_2+3)L_2\) be the patch radius of the second
kernel. Changing \(s\) intermediate links affects its frame functions
and frame probabilities only at the finitely many coarse centers whose
patches use those links. On the minimum branch this locality uses the
original \(\mathrm{Branches.frame\_unique}\) hypothesis: coinciding patch
fields have the same objective and therefore the same unique normalized
minimizing frame. An arbitrary nonunique choice would not justify this
step. On the axial branch every defining path stays in its patch.
A connector or its predictor can additionally
use a length-\(L_2\) straight path, or the neighboring endpoint frame.
Let \(E\) be all positive terminal bonds whose connector or either
endpoint frame can change. Counting all integer centers, without using
the coarse-spacing improvement, gives
\[
 |E|\le
 4[\,2(\mathrm{radius}_2+L_2)+3\,]^4s.                           \tag{20}
\]
The bound also covers repeated visits across periodic seams.

Fix all unaffected site tags and all bond tags outside \(E\).
Their frame probabilities, connector data, predictor probabilities and
noises are identical at \(V,\widetilde V\). Sum over every affected
site tag and every bond tag in \(E\). The original frame and predictor
probabilities sum to one, including zero-probability and unused tags.
Each affected bond noise lies in
\[
 \mathrm{penaltyZ}(\beta_2)^{-1}
 [\,e^{-2\beta_2\mathrm{penalty}_2},\,1\,].
\]
Therefore both conditional sums lie between the **same** remaining
factor times
\(\mathrm{penaltyZ}(\beta_2)^{-|E|}
 e^{-2\beta_2\mathrm{penalty}_2|E|}\) and that factor times
\(\mathrm{penaltyZ}(\beta_2)^{-|E|}\).
Summing the unchanged tags preserves this comparison. Thus
\[
\boxed{
 \frac{K^{\rm g}_{\beta_2}(V,V_2)}
      {K^{\rm g}_{\beta_2}(\widetilde V,V_2)}
 \le e^{2\beta_2\mathrm{penalty}_2|E|}
 \le
 \left\{
 e^{8\beta_2\mathrm{penalty}_2
       [\,2(\mathrm{radius}_2+L_2)+3\,]^4}
 \right\}^{s}.
}                                                               \tag{21}
\]
All Haar normalizers cancel as written. No continuity of the
branch selector or lower bound on an individual tag mass is assumed.
The original branch hypotheses needed for normalization remain those
of the imported October source.

Consequently (16)–(19) apply to the actual fixed-terminal two-kernel
density with
\[
 b=(1+\gamma^{-1})^{12}
 e^{8\beta_2\mathrm{penalty}_2
       [\,2(\mathrm{radius}_2+L_2)+3\,]^4}.                      \tag{22}
\]
If the terminal gauge field is fully integrated with its original
normalized Haar measure, its kernel integrates to one and \(a=1\)
applies to (3). This use of normalization does not integrate or remove
the retained fermions.

The factor in (22) is local in the number of changed links, but grows
with the later coupling. No comparison of the first-kernel tail with
this factor on the prescribed coupling sequence is claimed.

## 8. Direct Ward use and the remaining physical limits

The original PR75 condition uses the complete physical correlations
and the original signed partition. Its response at fixed output coupling
is the exact coupled response in [Coupled, equations (14)–(16)].
Equations (9), (13), and (16) supply inverse-free bounds for any specified
finite set of original source insertions and mass marks **while retaining
the full terminal polynomial**. They do not require an all-degree
logarithmic coefficient norm to state those bounds.

However the scalar in (16) is the empty coefficient of the blocked
density. The physical thermal normalization requires the full final
Berezin integral. In particular, it selects the coefficient containing
**every** retained \(\chi_2\) generator. It is not the empty coefficient.
Equation (18) cannot be called a physical Ward bound until that full
saturation and its signed normalizer have been estimated. If a terminal
lattice has a fixed number of sites, the number of saturated generators
is fixed; proving a complete growing-history supplier remains necessary.

Even with \(a=1\), (19) requires \(p\) to shrink with the number of
intermediate bonds. At fixed terminal gauge field the explicit later
kernel cost (22) also has to be paid. Neither the fine-field complement,
this growing-history condition, nor the Ward determinant
\(c_1\tau_2-c_2\tau_1\) is controlled here. The finite-volume result must
not be promoted to a physical root graph or to B08 closure.

## 9. Verification and sources

The companion replay checks complete finite source polynomials by exact
rational Berezin algebra, including a singular unrepaired matrix, the
varying retained source row, the retained quadratic contact, complete
mass marks, and all color-spin copies. It also checks the mask
generating-function and signed lower-bound identities. This is a finite
algebra verification, not numerical evidence for a Wilson trajectory,
not a Lean proof, and not independent human review.

[Alignment]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md
[Coupled]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9e1e1902bcf11ccf742f343225146f2ba6a837b8/n1/research/cliff40_20261126/13/coupled_physical_response.md
[Compatibility]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d7bd2c16ec772371aa3fbef24efab61c61e97b0a/n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md
[Youla]: https://doi.org/10.4153/CJM-1961-059-8

The October declarations used are `likelihood`, `noise`, `density`,
`chosen`, and `noise_mass` in `YM/RG/Block.lean`;
`radius`, `frameMass`, `frame`, `predictorMass`, and `predict`
in `YM/RG/Patch.lean`; and `price_range` in
`YM/Gauge/MatrixGroup.lean`, all at the unchanged source revision
b379615f559643d30b49fb2e05e1efb83d755fc8.

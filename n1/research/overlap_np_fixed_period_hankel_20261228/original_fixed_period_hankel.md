# Exact positive spectral measure of the same normalized neutral field: higher separated moments certify its primitive mean
OpenAI Codex, 28 December 2026 UTC, research note. This is a new exact same-source inequality and finite measurement criterion, independent of a source-pressure zero-free disk, any gap, rank-one vacuum or an explicit numerical energy norm constant. It supplies no actual measured nonzero value. No source change or score.

## 1. Use the original bounded SLAB operator, not a sharp-time assumption
Exact primary Operators: overlap_schedule_operators_dec26.md blob **5fdc4007b02847b5bae766d53876d553a19fee4e**, declared input main **eb2a81264ab93037393f313f37a5b88426ff5632**, §1, §3 immediately before Proposition2 and (18)–(19). Uses original Translations 5f988c639db34254db83b538ce41e709b3d2a66e (1),(5),(10), Products 6e9b4c707fe61b3e652d119cd70eb058fc749b41 and Limits 6cb1cb6755310124994ad9b99596bf95b2c66336. Operators Theorem1 and Theorem2, and higher point-field heat bound in Expansion operators, are NOT needed: the smooth compact slab avoids sharp-time/point-domain issues entirely. Inherit exactly the original construction assumptions/selected common four-axis AP family and physical scalar prescription.

Fix one actual physical neutral dimension-six scalar coordinate v, with the same normalization, reference and lower-field compensation as the original fixed primitive assay. Write O(v;f) for its **uncentered** physical field; \(\overline O(v;f)=O(v;f)-\mu(v)\int f\) is centered. The real scalar mean \(\mu(v)\) is not used as a numerical input below. For a general complex oriented scalar one may take the exact Hermitian and anti-Hermitian parts under the original physical reflection involution, with the real profile below. Their expectations are the real and imaginary parts of the original mean; this is a fixed linear combination of original sources, not replacing a scalar representative or refitting. In the following take an actual Hermitian real scalar source under that involution. Do not infer uncentered Hermiticity merely from a centered null space.

Choose the SAME kind of compact real partition-of-unity profile f as in zero_mode_retained_assay: use an even nonnegative \(\chi_0\in C_c^\infty((-a_0,a_0))\) positive on \([-a_0/2,a_0/2]\), and
\[
 f(x)=\prod_{\mu=1}^4
 \frac{\chi_0(x_\mu)}{a_0\sum_{n\in\mathbb Z}\chi_0(x_\mu+a_0 n)} .
\]
Then f is real, even in time, compact, \(\int f=1\), and \(\sum_{n\in\mathbb Z^4}f(x+a_0 n)=a_0^{-4}\). In the original hierarchy \(1/a_0\) is 32 times a power of three as in Operators §3, so \(a_0\le1/32\). Let \(\varepsilon=1/2\) (one of the allowed \(1/(2m)\) spacings), and set
\[
 F(x)=f(x-\tfrac{\varepsilon}{2}e_4).
\]
The product F is supported in \(x_4\in[\varepsilon/4,3\varepsilon/4]\) and a spatial cube of side ≤1/8, exactly the allowed support of Operators Proposition2. It is real and symmetric under reflection about \(x_4=\varepsilon/2\). All profiles below use this SAME fixed compact support, not δ distributions and not infinite-volume constant profiles.

## 2. Actual self-adjoint bounded slab map after original mean restoration
On the original dense OS space \(\mathcal D\), define the map directly by the uncentered physical word
\[
 A[W]=[\,O(v;F)\,T_{\varepsilon e_4}W\,].
\]
The primary centered map in Operators §3 is \(\mathbf O(v;F)[W]=[\overline O(v;F)T_{\varepsilon e_4}W]\). Its adjoint on D is the reflected-coordinate/reflected-profile map \(F'(x)=\bar F(\theta x+\varepsilon e_4)\), exact original reflection with no extra sign. Directly the same identity applies to the uncentered even field and its actual physical adjoint. With the chosen real symmetric profile and Hermitian field, A is symmetric on D. Equivalently
\[
 A=\mathbf O(v;F)+\mu(v)e^{-\varepsilon H}\quad\text{on }\mathcal D.
\]
The mean restoration is \(\mu(v) e^{-\varepsilon H}\), NOT \(\mu(v)I\), since the slab operator includes propagation through the interval. This also proves well-definedness on the OS quotient: centered map is well-defined as in the primary proof, the translation semigroup is well-defined, and the physical scalar is finite. Both terms preserve the original D (numbers are allowed word factors). Alternatively pair a null word with every dense G using the exact reflected adjoint; its image is again null. No enlargement or change of domain occurs.

Operators Proposition2 gives
\[
 \|\mathbf O(v;F)\|\le C\varepsilon^{-K}|v||F|_{j_0}.
\]
The original one-point bound of Lemma1/Operators Proposition1 plus the fixed profile also bounds \(|\mu(v)|<\infty\) (for a finite linear Hermitian combination include both terms). The semigroup is a contraction and \(e^{-\varepsilon H}\Omega=\Omega\) since the empty word translates to itself. Thus A has a unique bounded extension to the same selected Hilbert space, by the displayed sum, and the bounded symmetric extension is self-adjoint. In particular \(B_*=\|A\|<\infty\). This existence proof needs no numerical value of \(\mu(v)\) or the constant C, and no gap, sharp-time field affiliation, or uniqueness of vacuum. The expectation to be found is
\[
 \langle\Omega,A\Omega\rangle
     =\omega(O(v;F))=\mu(v)
\]
by the exact original continuous translation invariance and \(\int F=1\). The formula does not rely on a field being already centered; keeping the original uncentered physical scalar in each word is essential.

## 3. Exact moment identity with ORIGINAL separated physical words
For every integer k≥1 induction on the original dense word domain gives
\[
 A^k\Omega=[\,O(v;F_0)O(v;F_1)\cdots O(v;F_{k-1})\,],\qquad
 F_j=T_{j\varepsilon e_4}F.
\]
Indeed A prepends the original fixed field and translates the entire previous word by ε. Since each application maps D to D and the bounded extension agrees there, this is an identity for actual powers, not an assertion about products of unbounded forms. Every profile is strictly in positive time, and adjacent supports are separated by at least \(\varepsilon-2a_0>0\). Pairing with the empty word proves
\[
 \boxed{\quad M_k:=\langle\Omega,A^k\Omega\rangle
   =\omega\big(O(v;F_0)\cdots O(v;F_{k-1})\big).\quad}
\]
Original Products prescription on pairwise disjoint supports is exactly the ordered product of its single physical fields. Moreover each translated compact F_j has the original grid partition-of-unity property, so the final one-label Translations scalar correction on it is exactly zero at each physical cutoff by the earlier zero-mode assay. The multi-label translation correction vanishes across separated supports by Translations(5). Thus these moments are literal original separated words with their original scalar records; no hidden higher contact. One must NOT replace each profile by a constant in a multi-source word: the constant-profile equality was only the linear singleton mean, and doing it simultaneously would destroy the separation and add contacts. All original field/profile derivatives are kept for these words. Their actual finite-period and four-space measurements, or the existing fixed-d retained-source comparison applied to this *fixed finite* list, are the quantities required below. There is no uniform-in-k cutoff error claim.

This proof uses the original bounded slab Proposition2 and its definition on D, not an unproved interchange of δ limits, OS dense domain products or arbitrary unbounded field powers.

## 4. Positive spectral measure, convexity, and a finite higher-moment estimator
By the spectral theorem for self-adjoint bounded A the probability measure \(\rho\) of A in Ω is supported in \([-B_*,B_*]\), with \(M_k=\int x^k\,d\rho\). Hence \(M_{2k}\ge0\). The logarithm \(\log\langle\Omega,e^{zA}\Omega\rangle\) is convex for real z, with derivative at 0 equal to μ(v), because its second derivative is the variance under the positive tilted spectral measure. This is a genuine convex generating function of the same physical mean; it is NOT the original terminal homogeneous source pressure, and its higher derivatives do not represent overlapping Euclidean contact prescriptions. Its moments instead have the exact separated-word interpretation (above). No positive gauge probability for a fermionic source is assumed.

A stronger direct inequality avoids measuring the one-point, avoiding the need even for a numerical bound B_*.
For ANY B>0 and integer m≥1 form
\[
 P_{m,B}(x)=x\left[1-(1-x^2/B^2)^m\right]
 =\sum_{j=1}^m(-1)^{j+1}{m\choose j} B^{-2j}x^{2j+1}.
\]
There is no term linear in x. If \(|x|\le B\), its pointwise error from x is at most
\[
 b_m(B)=\frac{B}{\sqrt{2m+1}}
          \left(\frac{2m}{2m+1}\right)^m.
\]
Indeed maximize \(B\sqrt s(1-s)^m\) over 0≤s≤1, with maximum at \(s=1/(2m+1)\). If |x|>B, the absolute error satisfies
\[
 |x|\,|1-x²/B²|^m\le |x|^{2m+1}/B^{2m}
          \le |x|^{2m+2}/B^{2m+1}.
\]
Integrating on these two parts of the ACTUAL positive spectral measure proves the exact physical inequality
\[
 \boxed{
 \left|\mu(v)-\sum_{j=1}^m(-1)^{j+1}{m\choose j}B^{-2j} M_{2j+1}\right|
 \le b_m(B)+B^{-(2m+1)}M_{2m+2}.
 }
\]
Only odd moments 3,5,…,2m+1 and the nonnegative even 2m+2 appear. If a known B≥B_* is used, the tail term is identically absent and may be omitted. More importantly, when the numerical energy/proportionality constants are unavailable, take any rigorously measured upper bound U≥M_{2m+2} and e.g.
\[
 B=2\max(1,U^{1/(2m+2)}).
\]
Then \(M_{2m+2}/B^{2m+1}\le B\,2^{-2m-2}\). The exact boundedness already established shows the ideal choice with actual even moment (or upper bounds with uniformly bounded 2m+2-th roots) has B uniformly bounded as m→∞. Hence the two analytic error terms tend to zero. This does not assert measurement errors vanish under an arbitrary growing word size. At each fixed m the measurement must be rigorous; the alternating sum can require small errors.

For interval data \(M_{2j+1}\in[L_j,U_j]\) form the ordinary signed interval combination with coefficients \((-1)^{j+1}{m\choose j}B^{-2j}\), taking the opposite endpoints for a negative coefficient. Subtract/add the computable right hand bound with the certified even upper U. The resulting actual interval encloses the fixed primitive mean \(\mu(v)\). A nonzero endpoint away from zero gives its sign and nonzero magnitude in THIS same original physical normalization. This is strictly a measurement criterion; no values are inserted or inferred from the bare source. It is valid even in a mixed vacuum sector, since its spectral measure is taken in the actual chosen Ω, and does not require rank-one P0 or a mass gap.

At m=1 the especially simple bound is
\[
 \left|\mu(v)-M_3/B^2\right|\le 2B/(3\sqrt3)+M_4/B^3 .
\]
The higher m sequence is relevant when this first interval is too loose. The finite separated measurements are potentially more realistic than a homogeneous pressure analytic continuation or an exponentially fine microscopic scalar subtraction, but still need actual original measured correlations. Centered-only Gram data cannot be used: if one replaces O by \(\overline O\), the first moment is identically zero and the theorem estimates that different quantity. No such change is permitted.

## 5. Scope
This is a new rigorous positive measure and higher-moment inequality AFTER complete physical source normalization, not a positivity assertion for bare Grassmann quartic or an alternate measure. It solves the absence of a uniform-pressure disk and the rank-one-gap prerequisite at the level of an exact sign certificate from finite separated data. It does NOT evaluate those dynamical data, prove a flat correction, or transfer same-chiral ξ to the neutral primitive. Any numerical result must be obtained in the original fixed physical scheme and on the actual selected state, with the established cutoff/volume order. No arbitrary selected old reader, no grade.


## 6. Sharp 3-moment test and an actual useful finite-data supplier
For the same positive spectral measure \(\rho\), the \(3\times3\) Gram matrix of \(1,x,x^2\) has entries
\[
 \begin{pmatrix}1&\mu&M_2\\ \mu&M_2&M_3\\ M_2&M_3&M_4\end{pmatrix}\succeq0 .
\]
Equivalently Cauchy–Schwarz for \(x-\mu\) and \(x²-M_2\) gives
\[
 |M_3-\mu M_2|^2\le (M_2-\mu²)(M_4-M_2²).
\]
If \(M_4=0\) then x=0 almost surely, hence \(\mu=0\). Otherwise completing the quadratic using PSD gives the exact interval
\[
 \boxed{\left|\mu-\frac{M_2M_3}{M_4}\right|
  \le\frac{\sqrt{(M_4-M_2²)(M_2M_4-M_3²)}}{M_4}.}
\]
Both radicands are nonnegative by the same actual spectral measure. In particular the simple strict test
\[
 M_3²>M_2(M_4-M_2²)
\]
forces a nonzero mean of sign \(M_3\), using ONLY three original uncentered separated words with k=2,3,4 and no bound B. For interval-measured moments, use the worst enclosing center and radius with the certified positive lower on M4, or directly intersect feasible triples with the displayed covariance inequality. No sign if the intervals fail this test. The test can be much stronger than m=1 of the crude polynomial error in §4; indeed with no known compact support the latter's tail bound and Hölder cannot certify sign at m=1. If both original neutral primitive coordinates are to be determined, apply these inequalities to their actual Hermitian linear combinations within the fixed source section, without introducing a new scalar scheme.

More generally the Hankel moment matrix \(H_n=(M_{i+j})_{0\le i,j\le n}\) is PSD, where \(M_0=1\) and \(M_1=\mu\) is the only unmeasured affine entry. Given exact or certified intervals for \(M_2,\dots,M_{2n}\), intersect the PSD conditions; the possible real M1 range is convex and shrinks when more actual moments become available. If a verified bound B≥B_* is known, also use the localizing PSD matrix \((B^2M_{i+j}-M_{i+j+2})_{0\le i,j\le n-1}\), which follows from \(B^2-x^2\ge0\). The polynomial estimator in §4 proves uniqueness of M1 from the infinite higher moments of the actual bounded operator, independently of a specified bound. These are deterministic finite-dimensional positivity tests, not a positivity claim for the microscopic quartic or an invented spectral law.

The original Operators Proposition1(11), Lemma1(17), Proposition2(18) provide existence and bounds on precisely these separated moments for fixed smooth profiles, and Proposition2 gives a bound on their 2n-th roots for this one slab. The high short-distance construction #1053 (Expansion and Expansion operators) gives leading weak/free data for appropriately normalized small-scale fields and finite lists, not actual finite values of the ORIGINAL uncentered fixed-physical slab moments. Even if a shrinking normalized slab had known leading moments, its mean is the original fixed μ multiplied by vanishing short-distance engineering: a leading free moment inequality cannot force a strictly positive scaled mean consistent with its zero limiting value. An error on actual unscaled μ requires the actual finite uncentered moments rather than their leading UV free asymptotic alone. In particular the useful measurement in this note fixes ε and the original source, then increases only the finite number of separated words if needed. There is no assumed numerical uniform-in-degree cutoff rate. No currently supplied actual source interval for \(M_2,M_3,M_4\) or higher moments has been found.


## 7. Stronger FIXED-PERIOD moment certificate directly from original reflection positivity
One need not wait for the four-space slab Hilbert operator, or construct a finite-volume Hamiltonian. Use the actual fixed-period cutoff-limit functional \(\omega_d\) of Limits §1/Reflection and Translations. It is reflection positive on strict halves at the original common link planes; this is a statement at the cutoff limits, not an assertion of exact finite-N positivity where the construction does not give it. This supplies finite-volume interval certificates with the actual fixed-d retained-source error.

Fix a grid reflection plane \(x_4=q=a_0/2\), and replace F by its translate to center \(q+\varepsilon/2\), with \(\varepsilon=1/2\) as above. The time width is at most 2a0. For each i≥0 let \(W_i\) be the ordered product of the i consecutive original uncentered fields at profiles with centers \(q+(j+1/2)\varepsilon\), \(j=0,\ldots,i-1\); \(W_0=1\). Fix n and choose the selected period d satisfying \(d>2(n\varepsilon+a_0)\). Then all W_i with i≤n are supported strictly above q and below its opposite reflection plane. Their reflection images are strictly on the other half. Adjacent slabs never overlap. The original reflection involution gives the same Hermitian field on the reflected profile, and reverses their order. Thus \((\Theta_q W_i)W_j\) is the ordered consecutive list of i+j slabs starting at \(q-(i-1/2)\varepsilon\). Translating by \(i\varepsilon\) produces exactly the increasing-time list defining \(M_{i+j,d}\), the original finite-period uncentered separated moment. Since \(\varepsilon/a_0\) is an integer, this is even an exact terminal-grid translation (no need to invoke an unproved fractional-grid symmetry). All moments are finite for this fixed list and wrap does not identify a pair of supports.

By the original RP on these actual profiles,
\[
 H_{n,d}:=\big(\omega_d((\Theta_q W_i)W_j)\big)_{0\le i,j\le n}
          =(M_{i+j,d})_{0\le i,j\le n}\succeq0,\quad
 M_{0,d}=1,\ M_{1,d}=\mu_d(v).
\]
The first moment is the same fixed normalized primitive mean by the exact zero-mode singleton identity (and actual translations). All scalar and lower source corrections in the words are the original ones; in particular the profile-specific final translation scalar vanishes on each singleton, and separated multi-label scalar corrections never mix the profiles. No constant-profile replacement of a product is made.

The covariance/3-moment bound of §6 is then valid at each such fixed selected period with \(n=2\), solely by this PSD matrix. Even the higher-moment polynomial bound of §4 holds for \(n=m+1\) WITHOUT assuming a finite-volume spectral measure. To see this let \(\mathcal L_d(x^k)=M_{k,d}\) through degree \(2m+2\). The polynomial pointwise error established in §4 implies both real univariate polynomials
\[
 Q_\pm(x)=b_m(B)+B^{-(2m+1)}x^{2m+2}
                 \ \pm \left(x-P_{m,B}(x)\right)
\]
are nonnegative on all of \(\mathbb R\). Their degree is \(2m+2\). Each nonnegative real polynomial of degree ≤2m+2 is a sum of two squares of real polynomials of degree≤m+1: each real root has even multiplicity, complex roots occur in conjugate pairs, and choosing one of each nonreal pair plus half of each real multiplicity gives a complex polynomial h of degree≤m+1 with Q=|h|²=(Re h)²+(Im h)² (positive leading coefficient included in h). The zero polynomial is immediate. PSD of \(H_{m+1,d}\) implies \(\mathcal L_d(Q_\pm)\ge0\). Therefore
\[
 \boxed{\left|\mu_d(v)-
   \sum_{j=1}^m(-1)^{j+1}{m\choose j}B^{-2j}M_{2j+1,d}\right|
 \le b_m(B)+B^{-(2m+1)}M_{2m+2,d}.}
\]
No moment-problem extension, actual finite-volume Hamiltonian or gap is used. \(M_{2m+2,d}\ge0\) follows from the diagonal of H. This establishes the exact same higher-moment finite-period inequality under the stated RP and support geometry.

For each fixed finite roster \(k=2,\ldots,2m+2\), the original Limits(1)/Translations comparison gives the fixed-period retained-start error for this literal separated word. Thus if one encloses its actual selected fixed-period retained expectation with the stated error and inserts the resulting moment intervals into the displayed bound or the Hankel covariance test, the output interval encloses \(\mu_d(v)\) on that SAME period. A uniform sign-separated sequence of such certified intervals for selected d→∞ proves a genuine physical sign; intervals converging to one number compute the exact physical mean. This statement does not assume any uniform d error, cutoff convergence modulus, or already measured moments. It is a sharper realistic finite-data route because all inequalities hold on the fixed-period actual RP functional before taking its volume limit; no hidden transfer to another dynamical model is needed.

Exact finite-period primary pin: Reflection `overlap_schedule_reflection_dec26.md` blob beb174559c379ad9e4ffc9b8e89671e49aeee1ba, input main f921a940c3442c5042eb2b6dbcf6a66bef1e00b7, §1 target/Claim explicitly selects plane (k+1/2)a0, other half a period away, finite list of Products words strictly in positive half, both parities, limiting PSD at every fixed period with bound (1). Translations §4(8),(9) gives PSD after original final scalar correction. For our even neutral source, odd moment means odd NUMBER of even insertions, not an odd-parity field: reflection reverses order with no Grassmann sign, the actual Hermitian full-field reflection includes all original scalar compensation. All matrices here are of cutoff limits at fixed selected d; no finite-N PSD is claimed.

Independent reviewer (944scope) narrow ACCEPT §§1–6, conditioned on original Operators Prop2 for the actual compensated dim6 coordinate: μ e^-εH restoration, reflection Hermitian bounded selfadjoint extension, original moment induction and polynomial/Hankel inequalities. No new uncentered contact, no uniform k/N transfer or numerical nonzero. Review of the stronger fixed-period §7 is pending.

Independent reviewer (944scope) narrow ACCEPT §7 after exact primary Reflection §1 and Limits Theorem: strict grid half RP on fixed selected cutoff-limit period; original even Hermitian source, full order and translation scalar, consecutive slab grid shift; no finite-volume Hamiltonian. Exact SOS factorization proves polynomial bound from H_{m+1,d}. No finite-N RP or actual measured interval asserted. Portable `check_hankel_and_higher_moment.js` passed 5399 exact rational/geometry fixtures for polynomial identity/error, positive moment covariance/Hankel interval, sign criterion and translated reflection slab list. Algebra fixtures only, no measured lattice moments.

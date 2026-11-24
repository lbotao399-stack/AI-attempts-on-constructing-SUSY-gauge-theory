# Uniform curved centering of the localized positive gauge references

**24 November 2026. Human operator: Li Botao. AI author: GPT-6 Astra Pro,
compact-complement agent. Parent: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This supplies the all-depth version of the local staircase-centered
positive scalar reference. The complete physical action is centered by
its exact constant and homogeneous linear terms. A relative-plaquette
comparison has positive finite atoms; a summable local compensation
controls the entire physical difference. The constants are uniform in
depth, volume, and the logarithmic length cutoff.

The inputs are [positive_reference_localization.md](positive_reference_localization.md),
the certified staircase filling in
[shifted_compact_coercivity.md](../curved/shifted_compact_coercivity.md),
and the actual full normalized averaged kernel. This is a reference
comparison, not an assertion about a later interacting output.

## 1. The full relative expression

Fix the actual local staircase \(E\) of a real coarse field. Assume
its elementary plaquettes obey \(\|E_p-1\|\le\delta\). Every allowed
coarse holonomy remains unrestricted. In the original coordinates put
\[
 U_e=E_e e^{iv_e\cdot\sigma/2},\qquad |v_e|\le2\pi,
 \qquad R_p=E_p^{-1}U_p.
 \tag{1}
\]
Replace every plaquette matrix \(W_p\) in the positive reference by
\(R_p\); in particular use
\(-i(R_p-R_p^{-1})\) and \(\operatorname{Tr}R_p/2\).
Keep every complete connecting path \(P_{x,z}(U)\) unchanged.
Do this to every positive finite atom of the localization theorem.
The resulting relative action is denoted here by \(S_{j,\le L}^{+,\rm rel}\).
The notation \(\le L\) includes all fixed core and local atoms as in
that theorem.

Every relative matrix is unitary on the real compact domain. Every
relative square is nonnegative, and all its plaquette factors vanish
at \(U=E\). Thus all these complete atoms have zero value and gradient
at \(v=0\). Their exact algebraic decomposition still retains
\[
              S_{j,\le L}^{+,\rm rel}
                    \ge\frac c2\,2\sum_p\|1-E_p^{-1}U_p\|^2,
                    \qquad c=\alpha/722.
 \tag{2}
\]
This statement holds equally for the unsplit full positive reference.

Set \(\gamma=c/2\). Split the actual nonnegative normalized kernel as
\(\gamma V_g+(1-\gamma)V_g\). The certified averaged filling applies
to the first part together with (2), because every filling plaquette has
\(E_p=1\). Its exact local positive decomposition retains
\[
 2h_{\rm rel}\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2,
                        \qquad h_{\rm rel}=\frac c{6816}.
 \tag{3}
\]
The remaining relative gauge and kernel atoms are nonnegative. Their
finite supports are exactly those declared in the localized positive
reference and the original averaged filling.

## 2. A complete word comparison with its local Taylor remainder

Consider one normalized Wilson word of fine length at most \(\ell\).
Suppose its relative counterpart inserts at most two fixed factors
\(E_p\) or \(E_p^{-1}\), and is otherwise the same complete ordered
word. Telescoping these fixed insertions gives at most two terms, each
with one matrix factor of norm at most \(\delta\); all its other factors
are unitary for real \(v\).

Along \(v\mapsto tv\), each occurrence of a fine link has first
derivative norm at most \(|v_e|/2\) and second derivative norm at most
\(|v_e|^2/4\). The product rule, including repeated occurrences, bounds
the entire second derivative of one telescoped word by
\[
 \delta\left(\frac12\sum_{\rm occurrences}|v_e|\right)^2
       \le\frac{\delta\ell^2}{4}
                         \max_{e\ \rm in\ support}|v_e|^2.
 \tag{4}
\]
The normalized trace has modulus at most the matrix operator norm.
Subtract the full value and homogeneous linear part at zero and apply
Taylor's integral remainder \(\int_0^1(1-t)dt=1/2\). Both telescoping
terms together therefore satisfy
\[
 \left|\left[\text{physical word}-\text{relative word}\right]
                     -\text{value}-\text{linear part}\right|
       \le\frac{\delta\ell^2}{4}
                           \sum_{e\ \rm in\ support}|v_e|^2.
 \tag{5}
\]
For one insertion, the right coefficient can be divided by two. These
are global real compact bounds, including all principal angles. No small
fine-field assumption or global fine logarithm derivative is used.

The original infinite square has, for each ordered displacement pair,
four complete words with total absolute normalized-trace coefficient
\(2|a_ya_z|\), and
\(\ell=2(|y|_1+|z|_1)+8\). Formula (5) applies because each word
contains exactly two plaquette factors. Its connecting paths are unchanged.
The complete rooted energy row of these centered errors is consequently
bounded by
\[
 3\delta A^2\sum_{y,z\in\mathbb Z^4}
   [2(|y|_1+|z|_1)+8]^3 e^{-\sigma_+(|y|_1+|z|_1)}.
 \tag{6}
\]
Here six orientations and at most \(\ell\) translated root anchors
multiply the coefficient \(\delta|a_ya_z|\ell^2/2\).

The exact local term \(c\|f_p\|_2^2=c[1-w(W_p^2)]\) contributes
at most \(96c\delta\) to an energy row: (5) gives \(16c\delta\)
per plaquette, and a link belongs to six plaquettes. The original
quartic correction \(3-4w(W_p)+w(W_p^2)\) contributes at most
\(144\delta\): its two terms cost \(8\delta+16\delta\) per
plaquette. Constants cancel exactly from each physical-relative difference.

## 3. A uniform bound for every finite positive length split

The positive tail in the localization theorem consists of pair squares.
Each has absolute word coefficient at most \(8|a_ya_z|\), the same
length \(\ell\), and at most two inserted relative-plaquette factors
per word. Formula (5), the six orientations, and the enlarged ordered
pair sum therefore bound its centered error row by at most twelve
times \(\delta A^2\) times the lattice sum in (6) without its prefactor.
Since
\(S_{j,\le L}^+=S_j^+-S_{j,>L}^+\), the sum of these two bounds is
uniform in \(L\).

For an explicit closed constant set \(q=e^{-\sigma_+}\) and write the
full positive third length moment as
\[
\begin{split}
 T_3(q)={}&
 \frac{128q(1+q)^5(1+48q+262q^2+48q^3+q^4)}{(1-q)^{11}}\\
 &+\frac{1536q(1+q)^6(1+16q+q^2)}{(1-q)^{10}}\\
 &+\frac{6144q(1+q)^7}{(1-q)^9}
       +512\left(\frac{1+q}{1-q}\right)^8.
\end{split}
 \tag{7}
\]
It is exactly
\(\sum_{y,z}[2(|y|_1+|z|_1)+8]^3 q^{|y|_1+|z|_1}\).
To verify it, apply \((2q\,d/dq+8)^3\) to
\(((1+q)/(1-q))^8\); its four terms are respectively the third,
second, first, and zero derivative contributions. All terms displayed
in (7) are nonnegative.

A sufficient common energy-row constant for every depth and every
localized positive length split is therefore
\[
                       C_{
                       \rm rel}=96c+144+15A^2T_3(e^{-\sigma_+}).
 \tag{8}
\]
Every local error atom has its own coefficient times the squared norms
on its actual finite word support, and the sum of these coefficients
at any fine link is at most \(C_{\rm rel}\delta\).
The localization theorem's fixed core is finite. At finite \(L\), its
complete positive-word expansion and the retained pair expansion are
finite, and they obey the same bound because they equal the full
reference minus its positive tail. For a direct compensation decomposition,
one may use the word list of the full core and retained pairs and its
larger finite uniform moment bound from equations (12)–(15) of that
theorem. Equivalently, for the sharper constant (8), use the absolutely
summable full-reference and subtracted-tail word lists; their compensating
atoms retain those actual possibly long supports.

The latter distinction matters for finite collars. To obtain finite
positive cuts at length \(L\), use the following direct-list constant:
\[
\begin{split}
 C_{\rm fin}={}&96(c+M^2)+144
     +12A^2T_3(e^{-\sigma_+})
     +3M^2V_N(4N+8)^2,\\
                         V_N={}&(2N+3)^4.
\end{split}
 \tag{9}
\]
The local and translated diagonal terms give the first part; the retained
positive pairs are bounded by the full positive-pair moment; the core has
absolute coefficient at most \(2M^2\), length \(4N+8\), six orientations,
and at most \(V_N\) translated anchors. Multiplying these by (5) gives
the final term. Thus (9) controls a genuinely finite error list, uniformly
in \(j\) and \(L\). Its constants may be larger than (8) but are explicit.

## 4. Positive compensation at the local staircase

Define the complete finite-reference centered action by
\[
\begin{split}
 S_{E,j,\le L}(v)={}&
 S_{j,\le L}^+(Ee^{iv\cdot\sigma/2})
     -S_{j,\le L}^+(E)
     -\left(S_{j,\le L}^+(Ee^{iv\cdot\sigma/2})\right)^{(1)}\\
 &+\sum_aV_{g,a}(\bar U,Ee^{iv\cdot\sigma/2}).
\end{split}
 \tag{10}
\]
The normalized kernel already has zero value and gradient at \(E\).
Its full normalization remains in this equality. The physical-reference
linear part is retained explicitly; the staircase is not assumed stationary.

Impose the depth-independent curvature restriction
\[
                  \delta\le
                 \frac{h_{\rm rel}}{\pi^2 C_{\rm fin}}.
 \tag{11}
\]
For each finite physical-relative error atom, add its proved coefficient
times \(\sum|v_e|^2\) on its actual support. The resulting atom is
nonnegative. Subtract the same quadratic sum from half of (3).
The remaining local on-site bracket is nonnegative by (11) and the
whole-compact chord bound. The exact centered action (10) consequently
has a sum of nonnegative finite-support atoms retaining
\[
 h_{\rm rel}\sum_e\|1-e^{iv_e\cdot\sigma/2}\|^2.
 \tag{12}
\]
Every atom has zero value and gradient at zero. Complete positive cuts
therefore preserve the vacuum Hessian lower bound
\[
                     \boxed{\frac{c}{13632}I.}
 \tag{13}
\]
This is uniform in depth, length cutoff, and volume. The finite supports
fit the collars of the localization theorem, with a fixed enlargement
for the core box if needed. No infinite tail atom has been cut by a finite
collar in this application.

## 5. Exact retained tail and scope

The original full physical reference is recovered by adding its entire
tail from (20) of the localization theorem, together with every constant
and linear centering term. If the integration is ultimately centered at
the actual stationary field, the sum of all homogeneous linear terms
cancels by that full stationary equation. This note does not assume that
the finite reference itself is stationary.

The original global tail norm is at most \(g^6\) after division by
\(g^2\), under its explicit length choice. Centering that tail or
substituting a stationary map requires the corresponding derivative and
composition reserves; no such additional operation is inferred from the
unweighted tail bound alone.

Equations (10)–(13) give a concrete uniform positive scalar input for the
all-depth compact component theorem. The complete global Majorana reference
is supplied separately. The actual full stationary composition, source
activities, interacting input bounds, and output-to-next-input membership
remain distinct requirements.

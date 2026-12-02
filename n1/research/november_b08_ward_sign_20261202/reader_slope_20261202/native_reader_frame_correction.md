# Native spin-frame correction and the complete four-reader Gram floor

2 December 2026. Task `cliff40-16`, Issue #150, original Wilson–Majorana
B08.3.3; PR #292 input `36a8350b928c93aa84a1be1c319dff7405d2d341`.
The coordinating author checked the live main instructions at
`496b64b7c802cf87e13431a8b22630ea45a352a2`. Human operator: 李博滔.
Author: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/transverse_physical_bound`.
The frame error was identified independently by `/root/null_reader_review`
and `/root`. The paired-adjoint repair below was proposed by this author;
their subsequent checks are recorded in a separately attributed internal
AI review. They are not external human review or formal verification.

**Correction.** The displayed Clifford frame and filled-state coherent
column in [the original four-reader proof][four], equations (8)–(9), are
not in the same spin frame. Its claimed pointwise orthogonality between
an original filled-state source and its `gamma_0` transform is false.
The same frame mismatch affects the displayed mixed test coefficient in
[short], Section 3, and [plane], equations (11)–(13). The numerical Gram
floor nevertheless follows with its original constants: one native
filled-state test controls two coefficient combinations, and the same
test applied to the **complete coherent adjoint** controls the other two.
The proof below replaces the erroneous test argument. The historical
input files remain immutable evidence of the correction.

## 1. Source, normalization, and corrected statement

Use the original complete source columns, output spinor index `a`,
canonical density `F_m^can`, scalar spatial weight `v`, full Wilson
convolution `K`, and `M_g=(vF_m^can)^(1/2)` from [plane]. In the canonical
normalization used there, `T=M_g K M_g`; the full source has both outer
factors `M_g K` and `K M_g`. Throughout,

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
-\frac34\le m\le\frac1{2592},\qquad\beta\ge1.
\tag{1}
\]

Keep the original four-coefficient source

\[
\Phi_a=
\big[(v_1I+v_3\gamma_0)\chi^E
 +(v_2I+v_4\gamma_0)\chi^B\big]_a.
\tag{2}
\]

The complex coefficients are independent of the integrated fields.
The complete physical Hilbert space, all `6N^3` canonical modes, both
coherent orders, density derivatives, coincident contacts, and all four
output rows remain. The repaired short-time assertion is

\[
\boxed{
\sum_a\|T_{\Phi_a}\|_2^2
\ge 2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
       \sum_{j=1}^4|v_j|^2
\ge e^{-2400N^3}\beta^{-80N^3}\sum_{j=1}^4|v_j|^2.}
\tag{3}
\]

The norm is the full Hilbert–Schmidt norm on the physical Hilbert space.
No assertion about the norm of one selected Fock sector is made.

## 2. Native Clifford frame and the entire filled-state vector

The native convention is [density], equation (18):

\[
\gamma_0=\begin{pmatrix}I&0\\0&-I\end{pmatrix},\qquad
\gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},\qquad
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},\qquad
\epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\tag{4}
\]

Here the two-by-two Pauli matrices and `epsilon` have their original
canonical spinor meaning. The coherent map is the one in [source],
equation (8): annihilators occur on the left of the complete density,
creators on its right. In the original Majorana assembly,

\[
F_m^{\rm can}[\lambda]
=\binom{\epsilon(F_m^{\rm can}c^\dagger)^T}{cF_m^{\rm can}}.
\tag{5}
\]

The transpose turns the creator row into its two-spinor column; it
does not reverse operator order. On the gauge-invariant state with all
original modes occupied, the full adjoint coherent column is exactly

\[
\binom{\epsilon cF_m^{\rm can}|\mathrm{full}\rangle}
      {F_m^{\rm can}c^\dagger|\mathrm{full}\rangle}
=\binom{\epsilon cF_m^{\rm can}|\mathrm{full}\rangle}{0}.
\tag{6}
\]

Its first block still contains every higher-hole term. The differentiated
column has the same zero second block because
`(D_i^j F_m^can)c^dagger|full>=0`. Differentiating the input scalar
`K sqrt(v)` also preserves these output slots.

In (4), every `gamma_0 gamma_i` is offdiagonal and every spatial
`gamma_i gamma_k` is diagonal. Consequently the **entire adjoint electric
middle expression** applied to `(K sqrt(v))|full>` occupies the last two
output slots, while the entire adjoint magnetic expression occupies the
first two. This includes both terms in the electric anticommutator,
the differentiated complete density, and every higher-hole term.
Multiplication by `M_g^(-1)` and smoothing by `K^(1/2)` act on the physical
Hilbert space, so they preserve these exact output-slot statements.

It follows that the filled-state vector of (2) is precisely the filled-state
vector of the complete two-source combination with coefficients

\[
v_1-v_3,\qquad v_2+v_4.
\tag{7}
\]

Conjugating these coefficients when taking the adjoint leaves all squared
moduli below unchanged. In particular, the original electric test and its
`gamma_0` transform have inner product equal to the **negative** of its
squared norm; for the magnetic test it is the positive squared norm.
They are not orthogonal.

For comparison, the unitary conversion displayed after [density], (18),
is `2^(-1/2)[[I,-I],[I,I]]`. It transforms both the full source column and
all Clifford matrices. Transforming only `gamma_0` to its offdiagonal
form while retaining (6) is the exact source of the erroneous four-test
argument. A simultaneous spin-frame conversion preserves all inner
products just computed.

## 3. Native two-Cauchy estimate with all original factors

The two scalar diagonal overlaps in [plane], (11)–(12), remain exactly

\[
2\int dU\,v(K\sqrt v)^2
       \sum_{x,j,\,i<k}(F_{ik}^j)^2,
\qquad
\frac8{\beta^2}\sum_{x,i,j}
       \|D_i^j(\sqrt v K\sqrt v)\|_{L^2(dU)}^2.
\tag{8}
\]

Indeed summing the original two canonical input positions and all four
output rows gives coefficient two for each matching direction or plane
in the native frame. The first expression tests the whole magnetic
adjoint with its original one-hole CAR test. The second tests the whole
electric adjoint with the original scalar coefficient

\[
-\frac1\beta\big[
(D_i^j\log v)(K\sqrt v)+2D_i^j(K\sqrt v)\big].
\tag{9}
\]

The full-density filled-state coefficient equals one, so its derivative
in this tested matrix element is zero. Higher-hole terms remain in the
source and the second Cauchy vector. They have zero inner product with
these one-hole test vectors. In the native frame the electric and magnetic
test vectors occupy disjoint output slots, making their mixed product
zero **before** gauge integration. The frame-dependent displayed mixed
coefficient in the older proofs is therefore not used.

The scalar Haar estimates of [plane], Section 4, concern precisely (8)
and do not depend on the mistaken mixed coefficient. They give lower
bounds `exp(-462N^3) beta^(-20N^3)` and
`exp(-340N^3) beta^(-15N^3)` for the electric and magnetic terms,
respectively. Each is at least `exp(-500N^3) beta^(-20N^3)` on (1).
The native combined weighted overlap is consequently at least

\[
e^{-500N^3}\beta^{-20N^3}
\big(|v_1-v_3|^2+|v_2+v_4|^2\big).
\tag{10}
\]

The complete inverse auxiliary-test squared norm is at most

\[
2^{50}N^6\big(|v_1-v_3|^2+|v_2+v_4|^2\big).
\tag{11}
\]

This is [plane], (21)–(23): the magnetic and electric budgets are
`2^42 N^6` and `2^46 N^6`; all original links are smoothed and the
inverse is used only on these proved form-domain vectors. Changing
the output Clifford frame leaves their Euclidean coefficient norms
unchanged. The direct native output-slot orthogonality also suffices
for their combined estimate.

The first physical vector is exactly
`M_g^(-1) sqrt(v)|full>`, with squared norm at most `exp(40N^3)`.
The second set of four physical vectors is obtained by applying the
adjoint of the **whole middle expression of (2)** to
`(K sqrt(v))|full>`, then applying `M_g^(-1)`. By (6)–(7), its complete
squared norm is at most

\[
2^{24}N^6e^{120N^3}
\big(|v_1-v_3|^2+|v_2+v_4|^2\big).
\tag{12}
\]

This is the full absolute bound [plane], (9), applied to (7). It bounds
the full density derivative and all Fock occupations, not only the
one-hole coefficients used in (8).

The first Cauchy–Schwarz step pairs the auxiliary vectors with the
entire adjoint middle expression through `K^(-1/2)` and `K^(1/2)`.
By (10)–(11), the sum of the latter squared norms is at least

\[
\frac{e^{-1000N^3}\beta^{-40N^3}}{2^{50}N^6}
\big(|v_1-v_3|^2+|v_2+v_4|^2\big).
\tag{13}
\]

That sum is the matrix element of the complete mark `T_(Phi_a)`
between the first vector and the second vectors above: both outer
`M_g` factors and both `K` factors remain. The second Cauchy–Schwarz
step, using their full norms, therefore proves

\[
\begin{split}
\sum_a\|T_{\Phi_a}\|_2^2
&\ge
\frac{e^{-2000N^3}\beta^{-80N^3}}
 {(2^{50}N^6)^2e^{40N^3}
        (2^{24}N^6e^{120N^3})}
 \big(|v_1-v_3|^2+|v_2+v_4|^2\big)\\
&=2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
 \big(|v_1-v_3|^2+|v_2+v_4|^2\big).
\end{split}
\tag{14}
\]

If both combinations vanish, this inequality is the trivial zero lower
bound and no division by their squared norm is needed. For nonzero
combinations, (10) is squared once in each Cauchy step; the factors
in (11) and (12) cancel three of the four powers of their squared
coefficient norm. This accounts for the exact linear homogeneity of
(14).

## 4. Apply the same test to the complete coherent adjoint

The native row-adjoint matrix from (4) is

\[
-C\gamma_0=\begin{pmatrix}0&\epsilon\\-\epsilon&0\end{pmatrix}.
\tag{15}
\]

It is unitary and anticommutes with `gamma_0`. Complete Haar skew
adjunction of the electric anticommutator and both original coherent
orders give, separately for the electric and magnetic sources,

\[
T_{\chi^E_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^E_b},
\qquad
T_{\chi^B_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^B_b}.
\tag{16}
\]

These are the native identities established in [plane], Section 2.
Thus complete adjunction of (2) sends its coefficient vector to

\[
(\overline v_1,\overline v_2,-\overline v_3,-\overline v_4)
\tag{17}
\]

followed by the common unitary (15). The full physical Hilbert–Schmidt
norm of an operator equals that of its adjoint. Applying (14) to (17)
therefore gives a second inequality for **the same complete source**:

\[
\sum_a\|T_{\Phi_a}\|_2^2
\ge2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
 \big(|v_1+v_3|^2+|v_2-v_4|^2\big).
\tag{18}
\]

Averaging (14) and (18) uses the exact identity

\[
\frac12\big(
 |v_1-v_3|^2+|v_1+v_3|^2
 +|v_2+v_4|^2+|v_2-v_4|^2\big)
=\sum_{j=1}^4|v_j|^2.
\tag{19}
\]

This proves the first inequality in (3) with no additional numerical
loss. The second follows from
`124 log(2)+18 log(N) <= 142N^3 < 240N^3` for `N>=1`.
The two uses of the filled-state vector are tests of a full operator
and its full adjoint. They neither alter the state space nor suppress
any source coefficient.

## 5. Restored thermal floor and the exact limit of the correction

The upper and both inverse-form bounds in [four], Section 3, are
independent of the erroneous test orthogonality. Their actual full
kernel and left inverse budgets are `exp(192N^3)` and `exp(154N^3)`
before splitting the two reader combinations. The factor two from
the triangle inequality fits inside `exp(200N^3)`. Equation (17)
supplies the right inverse bound in the same complete norm.
Consequently, with (3),

\[
\begin{split}
\sum_a\|T_{\Phi_a}\|_2^2&\le e^{200N^3}\sum_{j=1}^4|v_j|^2,\\
\sum_a\|T^{-1/2}T_{\Phi_a}\|_2^2&\le e^{200N^3}\sum_{j=1}^4|v_j|^2,\\
\sum_a\|T_{\Phi_a}T^{-1/2}\|_2^2&\le e^{200N^3}\sum_{j=1}^4|v_j|^2.
\end{split}
\tag{20}
\]

The inverses denote exactly the closed Hilbert–Schmidt forms of the
source factorization, not bounded inverses on arbitrary vectors.
The original two-arc form and its exact same-period partition are

\[
\langle\Phi,\Phi\rangle_t
=\frac1{N^3Z_N}\sum_a
 \|T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}\|_2^2,
\qquad Z_N=\operatorname{Tr}_{\rm phys}T^N.
\tag{21}
\]

The unchanged inverse-moment and Jensen calculation of [plane],
(26)–(27b), now applies using the **repaired** lower bound (3).
Each short-time logarithmic energy is at most
`N^3(2640+80 log beta)`. The propagated sum is at most
`(16/5)N^3(2640+80 log beta)` because
`(N-4)/(N/3-2)<=16/5`. Keeping
`Tr_phys T^2<=exp(86N^3)`, the original normalization in (21) gives

\[
\begin{split}
\langle\Phi,\Phi\rangle_t
&\ge\frac{e^{-[2566+2640(N-4)]N^3}}{N^3}
       \beta^{-80(N-3)N^3}\sum_{j=1}^4|v_j|^2\\
&\ge e^{-2640N^4}\beta^{-80N^4}\sum_{j=1}^4|v_j|^2.
\end{split}
\tag{22}
\]

The four-reader Gram and its original interference terms therefore
retain the lower bound stated in [four], (16). In particular,

\[
c_2(t)-|c_1(t)|\ge2e^{-2640N^4}\beta^{-80N^4}.
\tag{23}
\]

The positive one-link and kinetic-form estimates obtained from these
same source energy moments retain their original constants. This
repair does **not** compare the reader slopes
`-partial_0^c c_2` and `|partial_0^c c_1|`. Positivity of their original
Ward spin weight requires a separate argument. No negative-endpoint
Ward sign or scoring increment follows from (3) or (23).

## 6. Reproducibility and scope of the exact checks

`native_reader_frame_sources.json` records immutable bytes for the five
sources below. The adjacent author verifier checks the native Clifford
algebra, the complete noncommuting six-mode Gaussian density, both
coherent orders, the entire filled-state source including higher-hole
terms, the paired-adjoint coefficient transformation, and the exact
coefficient and exponent arithmetic. Its finite three-position skew
matrix fixture checks the complete electric anticommutator algebra;
it is not a discretized Haar derivative or a replacement gauge law.

Run from this directory with an explicit immutable cache:

```sh
python3 -I -B verify_native_reader_frame.py \
  --source-cache /path/to/source-cache \
  --output native_reader_frame_receipt.json
```

The receipt binds this proof, the verifier, manifest, and every imported
source. The all-volume lower bound is the analytic two-Cauchy calculation
(8)–(22), with the original scalar Haar estimates retained. The replay
does not evaluate the unrestricted interacting gauge integral or supply
Lean verification.

[four]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e29f4c008f45ef84958ac43ecf7689e26127646a/n1/research/november_b08_ward_sign_20261202/gram_changed_source_20261202/reader_closed_current_gram.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[short]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/4c0b7dd456020c8b721e2b034e493e4e83934808/n1/research/november_b08_ward_sign_20261202/complete_density_transfer_identity.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_signal/determinant/sources/source_transfer_theorem.md

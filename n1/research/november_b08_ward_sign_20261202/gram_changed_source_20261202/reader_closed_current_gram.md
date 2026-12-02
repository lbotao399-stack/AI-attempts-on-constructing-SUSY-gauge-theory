# The complete current Gram with both original spinor readouts

**Correction, 2 December 2026.** The pointwise four-test orthogonality
claimed in equations (8)–(9) below combines a transformed temporal
Clifford matrix with an untransformed native filled-state source column.
That argument is invalid. The [native spin-frame correction](../reader_slope_20261202/native_reader_frame_correction.md)
replaces it by two complete tests, applied to the source and its coherent
adjoint, and proves the same short-time and thermal Gram floors with
unchanged constants. Use that corrected proof for these lower bounds.
The original text below is retained to identify the error; its older
receipts bind the immutable historical version, not this notice.

Human operator: 李博滔. AI system: OpenAI ChatGPT, GPT-6 Astra Pro. The extension was proposed by `/root`; this derivation and author replay are by `/root/ward_mass`. Distinct internal AI reviews are supplied separately. Task `cliff40-16`, Issue #150, original Wilson–Majorana B08.3. The coordinator checked the current main instructions at `2bc49aaff6fcbe8e9540c05a3938772989327073`, including `n1/AGENTS.md`; the current PR #292 input is `2c176c5f0366f673052eabea30a6cc0397d39f59`.

This note proves a new actual-current bound for independently weighted electric, magnetic and readout-transformed currents. It preserves every original gauge variable, fermion mode, coherent derivative, contact and output spinor position. It establishes neither the original negative Ward numerator nor a score increment.

## 1. Four original source columns and the unchanged constants

Throughout,

\[
 3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
 -\frac34\le m\le\frac1{2592},\qquad\beta\ge1.
 \tag{1}
\]

Use the complete currents and exact source normalization of the [published source-plane theorem][plane]. For arbitrary complex scalar coefficients `v_1,v_2,v_3,v_4`, the full marked source is

\[
 \Phi_a=
 \big[(v_1I+v_3\gamma_0)\chi^E
       +(v_2I+v_4\gamma_0)\chi^B\big]_a.
 \tag{2}
\]

The coefficients may depend on the cutoff and bare parameters. They do not depend on the integrated fields. Equation (2) is a linear combination of the original complete four-output source columns; no spinor position or physical state is removed. In particular the original current has coefficients `(1,1,0,0)`, and its other original readout has coefficients `(0,0,1,1)`.

The following bounds hold with exactly the constants of the two-column theorem:

\[
\boxed{\begin{aligned}
 e^{-2400N^3}\beta^{-80N^3}\sum_{j=1}^4|v_j|^2
 &\le\sum_a\|T_{\Phi_a}\|_2^2
 \le e^{200N^3}\sum_{j=1}^4|v_j|^2,\\
 \sum_a\|T^{-1/2}T_{\Phi_a}\|_2^2
 &\le e^{200N^3}\sum_{j=1}^4|v_j|^2,\\
 \sum_a\|T_{\Phi_a}T^{-1/2}\|_2^2
 &\le e^{200N^3}\sum_{j=1}^4|v_j|^2.
\end{aligned}}
\tag{3}
\]

As in the donor, inverse products mean the closed Hilbert–Schmidt forms supplied by their complete factorizations. For the original normalized thermal form,

\[
 \langle\Phi,\Psi\rangle_t
 =\frac1{N^3Z_N}\sum_a\operatorname{Tr}_{\rm phys}
 \left[T^{N-t-2}T_{\Phi_a}^{\dagger}T^{t-2}T_{\Psi_a}\right],
 \tag{4}
\]

the exact physical Gram floor and the sum of the two propagated energy moments are respectively

\[
 \boxed{\langle\Phi,\Phi\rangle_t
 \ge e^{-2640N^4}\beta^{-80N^4}\sum_{j=1}^4|v_j|^2,}
 \tag{5}
\]

\[
 \boxed{\text{left energy moment}+\text{right energy moment}
 \le\frac{16}{5}N^3(2640+80\log\beta).}
 \tag{6}
\]

Each moment in (6) is the original form of `-log(T/||T||_kin)` divided by the same `N^3 Z_N <Phi,Phi>_t`. The complete formula is (26)–(27) of [plane], with (2) as the entire source. No replacement partition function is used.

## 2. Complete density and the two physical tests

All notation in this section is inherited from [the complete short-time theorem][short]. In particular `v` without a subscript is the original spatial Wilson multiplication, `F_m^can` the full canonical density, `K` the product of every spatial-link Wilson convolution, `M_g=(vF_m^can)^(1/2)`, and `T=M_g K M_g`.

The original one-particle bounds on (1) are

\[
 \frac14I\le B_m\le\left(7+\frac1{2592}\right)I<8I,
 \quad
 \|F_m^{\rm can}\|,\|(F_m^{\rm can})^{-1}\|\le e^{40N^3},
 \quad
 \|D_i^jF_m^{\rm can}\|\le48e^{40N^3}.
 \tag{7}
\]

Their proof, including every complementary occupation and both pairing factors, is [plane], (5a)–(6). All four source columns in (2) use the same complete middle expressions from [plane], (5), and the same two outer `M_g` and two `K` factors.

The relevant original Clifford frame is

\[
 \gamma_0=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix},\qquad
 \gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},
 \qquad\epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
 \tag{8}
\]

This is the frame explicitly used for the full-spinor trace in [short], Section 3. The complete coherent source orders are `F[psi]=cF` and `F[bar psi]=F c^dagger`. Hence, on the physical state with all original `6N^3` canonical modes occupied, the four adjoint coherent rows have the exact form

\[
 \begin{pmatrix}
 \epsilon cF_m^{\rm can}|\mathrm{full}\rangle\\
 F_m^{\rm can}c^\dagger|\mathrm{full}\rangle
 \end{pmatrix}
 =
 \begin{pmatrix}
 \epsilon cF_m^{\rm can}|\mathrm{full}\rangle\\0
 \end{pmatrix}.
 \tag{9}
\]

This equality is the action of the complete operators on that test vector. The upper rows contain all their higher-hole terms. Differentiating the full density gives exactly the same output-slot statement: `(D F)c^dagger|full>=0`, while `epsilon c(D F)|full>` remains complete and is generally nonzero.

Both `gamma_0 gamma_i` and every `gamma_i gamma_k` are block diagonal in (8). Therefore the entire magnetic and electric adjoint middle expressions, including their full differentiated density and scalar gauge derivatives, applied to `(K sqrt(v))|full>` have zero last two output slots. Applying `gamma_0` exchanges the two pairs of output slots. The original and exchanged complete vectors are orthogonal in the full four-output direct sum, before any gauge integration. Multiplication by `M_g^(-1)` or `K^(1/2)` acts on the physical Hilbert space and preserves this output-slot identity.

The same fact holds for the auxiliary tests of [plane], Sections 3–5. Their creation map is `(epsilon,0)^T`. Their complete weighted electric and magnetic diagonal overlaps are at least `exp(-500N^3) beta^(-20N^3)`; their mutual overlap is exactly zero after the original Haar integration by parts. That cancellation uses the complete Clifford coefficient `-2 epsilon_(ik ell)` and the full four-leaf clover's absence of direction-`ell` links. For their `gamma_0` transforms the diagonal and mutual overlaps are identical. Every overlap between an original test and an exchanged test vanishes pointwise by the full output-slot identity (9).

Consequently the four-test weighted Gram is the direct sum of two copies of the complete two-test weighted Gram. On a unit four-component coefficient vector it is at least `exp(-500N^3) beta^(-20N^3)`. This is a calculation with physical test vectors for the unchanged source; none of those vectors replaces that source.

The entire inverse-test norm still costs at most `2^50 N^6`. Indeed the two original tests cost that amount times `|v_1|^2+|v_2|^2`, and the exchanged tests cost it times `|v_3|^2+|v_4|^2`; their cross term is zero. Crucially, the full second test in the double Cauchy calculation also has the orthogonality (9), not merely its one-hole coefficient. Its norm bound therefore remains `2^24 N^6 exp(120N^3)`, with every higher Fock term retained. The first test remains `M_g^(-1)sqrt(v)|full>`, of squared norm at most `exp(40N^3)`.

Both Cauchy steps and all outer factors of [plane], (24)–(25), now give exactly

\[
 \sum_a\|T_{\Phi_a}\|_2^2
 \ge
 \frac{e^{-2000N^3}\beta^{-80N^3}}
 {(2^{50}N^6)^2e^{40N^3}
             (2^{24}N^6e^{120N^3})}
 =2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
 \ge e^{-2400N^3}\beta^{-80N^3}
 \tag{10}
\]

for unit coefficients. Homogeneity restores the factor in (3).

## 3. Full upper bounds and the separate adjoint signs

The full operator does not have the special test-vector zeros in (9). Its bound must allow both independent reader combinations. Write it as the sum of the original two-column combination with coefficients `(v_1,v_2)` and the `gamma_0` transform of the combination with coefficients `(v_3,v_4)`. The complete direct-sum norm inequality costs at most a factor two.

Before weakening to `exp(200N^3)`, the donor's actual full-kernel and left inverse-form upper budgets are

\[
\begin{aligned}
 4\,72^2N^6e^{160N^3}2^{6N^3}&\le e^{192N^3},\\
 2^{22}N^6e^{120N^3}2^{6N^3}&\le e^{154N^3}.
\end{aligned}
\tag{11}
\]

For the first line use `log 4<2`, `2 log72<18`, `6 logN<=6N^3` and `6N^3 log2<6N^3`. Their exponent sum is `2+18+6+160+6=192`. The second line has `22+6+120+6=154`. The complete canonical dimension `2^(6N^3)` and all four output rows remain. Since `N^3>=1` and `log2<1`,

\[
 2e^{192N^3}<e^{193N^3}<e^{200N^3},\qquad
 2e^{154N^3}<e^{155N^3}<e^{200N^3}.
 \tag{12}
\]

This proves the upper and left inverse-form bounds in (3) without assuming orthogonality of the general source operators.

The original coherent row-adjoint matrix `-C gamma_0` is the block matrix with rows `(0,epsilon)` and `(-epsilon,0)`. It is unitary and anticommutes with `gamma_0`. The two original sources separately obey the adjoint law proved in [plane], Section 2. Their readout-transformed sources instead obey

\[
 T_{(\gamma_0\chi^E)_a}^{\dagger}
 =-(-C\gamma_0)_{ab}T_{(\gamma_0\chi^E)_b},
 \qquad
 T_{(\gamma_0\chi^B)_a}^{\dagger}
 =-(-C\gamma_0)_{ab}T_{(\gamma_0\chi^B)_b}.
 \tag{13}
\]

Thus complete adjunction sends the four coefficients to
`(conjugate(v_1),conjugate(v_2),-conjugate(v_3),-conjugate(v_4))`, followed by the common unitary row-adjoint matrix. Their squared coefficient norm is unchanged. Apply the already proved left inverse bound to that full coefficient vector to obtain the right inverse bound. A general complex marked source is never assumed equal to its own coherent adjoint.

The two separate inverse moments give exactly `N^3(2640+80 log beta)` for each short-time logarithmic energy. The asymmetric spectral tilting proof of [plane], Section 6, uses both of these bounds and requires no exchange symmetry of the source's ordered spectral weights. Its factor `(N-4)/(N/3-2)<=16/5` is unchanged, proving (6).

Finally the full kernel still has `Tr_phys T^2<=2^(6N^3) exp(80N^3)<=exp(86N^3)`. Use the actual `Z_N=Tr_phys T^N`, exactly as in [plane], (27a)–(27b). The unchanged lower bound (10), both inverse moments and remaining `||T||_kin^(-2)` yield

\[
 \langle\Phi,\Phi\rangle_t
 \ge \frac{e^{-[2566+2640(N-4)]N^3}}{N^3}
       \beta^{-80(N-3)N^3}\sum_{j=1}^4|v_j|^2
 \ge e^{-2640N^4}\beta^{-80N^4}\sum_{j=1}^4|v_j|^2.
 \tag{14}
\]

This proves (5) in the original signed-law normalization.

## 4. The four-by-four physical Gram keeps every interference term

Let `G` be the original two-by-two electric/magnetic Gram from [plane], and let `H` have the same ordered entries with `gamma_0` acting on the second complete source. This introduces only a matrix record of existing original readouts:

\[
 G=\begin{pmatrix}
 \langle\chi^E,\chi^E\rangle_t&\langle\chi^E,\chi^B\rangle_t\\
 \langle\chi^B,\chi^E\rangle_t&\langle\chi^B,\chi^B\rangle_t
 \end{pmatrix},\qquad
 H=\begin{pmatrix}
 \langle\chi^E,\gamma_0\chi^E\rangle_t&\langle\chi^E,\gamma_0\chi^B\rangle_t\\
 \langle\chi^B,\gamma_0\chi^E\rangle_t&\langle\chi^B,\gamma_0\chi^B\rangle_t
 \end{pmatrix}.
 \tag{15}
\]

The thermal powers and the polar representation change act on the physical Hilbert space, while `gamma_0` acts on the full output spinor. They commute. Since `gamma_0^dagger=gamma_0` and `gamma_0^2=I`, both `G` and `H` are Hermitian, and the exact four-column Gram is

\[
 \boxed{\begin{pmatrix}G&H\\H&G\end{pmatrix}
 \succeq e^{-2640N^4}\beta^{-80N^4}I_4.}
 \tag{16}
\]

For every coefficient vector the quadratic form of (16) equals (4) with the complete source (2), including all electric/magnetic and differently readout-transformed interference terms. This is stronger than knowing the two-column inequalities and invariance under a common unitary readout. Those facts alone do not control the norm of a sum in which the two terms have different readouts.

Evaluating the same complete four-column form on coefficients `(v_1,v_2,v_1,v_2)` and `(v_1,v_2,-v_1,-v_2)` gives

\[
 G+H\succeq e^{-2640N^4}\beta^{-80N^4}I_2,
 \qquad
 G-H\succeq e^{-2640N^4}\beta^{-80N^4}I_2.
 \tag{17}
\]

Only scalar coefficient vectors have been substituted into the full Gram; all original output positions and thermal states remain in every trace. In particular the full original current obeys

\[
 \langle\chi,\chi\rangle_t
 -\left|\langle\chi,\gamma_0\chi\rangle_t\right|
 \ge2e^{-2640N^4}\beta^{-80N^4},
 \qquad\chi=\chi^E+\chi^B.
 \tag{18}
\]

The original coherent trace and readout dictionary is [the complete-current Wronskian theorem][readers], (8)–(12). It identifies `c_2=<chi,chi>_t` and `c_1=<chi,gamma_0 chi>_t` with the original odd ordering and both thermal arcs. Those identities use the same positive canonical transfer and coherent adjoint throughout (1). Thus (18) is the quantitative original bound

\[
 \boxed{c_2(t)-|c_1(t)|\ge2e^{-2640N^4}\beta^{-80N^4}.}
 \tag{18a}
\]

Its cutoff dependence does not establish a uniform orientation or conditioning estimate for the Ward fitting matrix.

## 5. Actual gauge and kinetic forms for independent readouts

The spatial covariance used in the one-link theorem remains valid for (2). The original `gamma_0` commutes with every proper spatial spin rotation. Hence all four columns transform by the same full spinor representation, and their arbitrary scalar combination retains the translation and cubic symmetries needed for the original per-link averaging.

In the kinetic-centered representation, transform the entire transfer and all four source columns by the same exact polar unitary. The normalized one-link logarithmic form on every nonzero source (2) is at most

\[
 \log\frac{54\pi\sqrt e}{25}
 +\frac{6\pi}{1+m}+\frac32\log(1+4\beta)
 +\frac{16}{15}(2640+80\log\beta).
 \tag{19}
\]

Consequently each of the four complete fundamental half-conjugation squared errors is bounded by five times (19) divided by `beta`, plus `4/beta^2`. The original auxiliary fundamental norm factor is exactly two. The positive centered one-link score is bounded by four times (19) divided by `beta`, plus `1/beta`. These are precisely the positive forms and original cut specified in [haar] and [bilinear], with the complete source (2).

The full adjoint-link absolute-error form of [bilinear], (10)–(11), also applies, with the unambiguous bound

\[
\begin{aligned}
 &2\sqrt{\frac2\beta\left[
 \log\frac{54\pi\sqrt e}{25}+\frac{6\pi}{1+m}
 +\frac32\log(1+4\beta)+\frac{16}{15}(2640+80\log\beta)
 \right]}\\
 &\quad+\frac4\beta\left[
 \log\frac{54\pi\sqrt e}{25}+\frac{6\pi}{1+m}
 +\frac32\log(1+4\beta)+\frac{16}{15}(2640+80\log\beta)
 \right]+\frac6\beta.
\end{aligned}
\tag{19a}
\]

The same bound holds for the absolute-adjoint form and every original orientation. Its auxiliary color norm factor is exactly three. No squared adjoint-error claim is inferred from a first logarithmic moment.

In the original potential-centered representation, the unchanged full potential comparison gives

\[
 \frac{\displaystyle\sum_a\left\|
 \left(1-\frac12\operatorname{tr}U_p\right)^{1/2}
 T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}\right\|_2^2}
 {N^3Z_N\langle\Phi,\Phi\rangle_t}
 \le
 \frac{\frac{16935}{2}+6\log(m+7)+3\log1536
                  +\frac{521}{2}\log\beta}{3\beta}.
 \tag{20}
\]

Its left side is also at most two. The complete fundamental plaquette-chord squared form costs exactly twice this bound, with the full auxiliary factor two. Every expression is at the stated original thermal cut; a bare potential multiplier is not silently substituted for its kinetic polar transform.

Because (19)–(20) and the corresponding error estimates hold for every four-component coefficient vector, their entire matrices are dominated by the same scalar bounds times (16). In particular, Cauchy–Schwarz in each positive form bounds its mixed pairing between any two independently readout-transformed complete currents by that scalar bound times
`sqrt(<Phi,Phi>_t <Psi,Psi>_t)`. For a fundamental error the mixed bound uses the square root of its squared-error constant; for an adjoint error use its absolute and absolute-adjoint forms. Both original readers and their different placements in the two source columns are included simultaneously.

At `m=-1/2`, `beta=4 log N`, the normalized score, plaquette and transport-error bounds tend to zero. The one-link logarithmic moment itself is not asserted to tend to zero. The conservative constants do not give smallness on the finite prefix.

## 6. What the Gram actually gives relative to the original current

For the complete original current the denominator is exactly

\[
 \langle\chi,\chi\rangle_t
 =G_{11}+G_{22}+2\operatorname{Re}G_{12}.
 \tag{21}
\]

For any particular complete changed source that has been identified exactly as (2), its squared norm relative to the original current is its four-column quadratic form from (16), divided by (21). This statement keeps the actual interference terms. It neither substitutes the sum of diagonal norms for (21) nor divides by a coefficient-space floor to claim smallness.

For example the scalar electric term in [bilinear], (20), is exactly `-(1/beta+partial_beta log lambda_0) T_(chi^E)`. Its complete squared relative norm is

\[
 \left|\frac1\beta+\partial_\beta\log\lambda_0\right|^2
 \frac{G_{11}}{G_{11}+G_{22}+2\operatorname{Re}G_{12}}
 \le\frac1{\beta^2}
 \frac{G_{11}}{G_{11}+G_{22}+2\operatorname{Re}G_{12}}.
 \tag{22}
\]

For its mixed original identity and `gamma_0` readouts, the exact numerators before taking absolute values are respectively `-(1/beta+partial_beta log lambda_0)(G_11+G_21)` and `-(1/beta+partial_beta log lambda_0)(H_11+H_21)`. Dividing by (21) therefore keeps the original signed mixed orientation. Cauchy gives the valid upper bound

\[
 \frac1\beta
 \left[\frac{G_{11}}
 {G_{11}+G_{22}+2\operatorname{Re}G_{12}}\right]^{1/2}
 \tag{23}
\]

for either normalized mixed magnitude. Equations (22)–(23) do not replace the displayed Gram ratio by one or claim that the resulting bound is small. They identify exactly what the reader-complete Gram pays and what physical comparison is still missing.

The additional differentiated-density, point-split cubic and transported-curvature residuals are not identified as constant-coefficient sources of the form (2). The internal density derivative and higher odd terms of each original electric current are already fully included; they have not been discarded or separately approximated. A new ordered residual may be estimated by Section 5 only after its whole operator, source and polar transformation have actually been matched to the stated cut.

The [actual-density transport calculation][density] proves why a bound on a local balanced density derivative or on `D log F` cannot by itself move that mark through the thermal arcs. Its full Wilson pairing witness remains compatible with the new Gram theorem. The signed negative numerator, the required mixed orientation, the compatible tuned trajectory and the unchanged score remain open.

## 7. November source requirement and exact verification

The primary November declaration is [Calibration.lean][calibration] at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`: `SourceRead.TaperHol.test`, lines 99–105, reads the actual marked-to-unmarked density, and `Calibration.Transported`, lines 167–171, requires that actual marked density to be carried on the same run. This note supplies an original Majorana source-family estimate at its actual cuts and normalization. It does not assert those calibration laws, import a QCD flavor theorem or alter the physical renormalization condition.

The adjacent verifier checks the complete six-mode canonical density and a noncommuting full density derivative, every four-output source row, all four independent reader columns, the full higher-hole output identity, both separate adjoint signs, the exact block Gram and positive forms, and every new constant. Its rational fixtures retain all 64 states; the arbitrary-volume proof is above and in the pinned donor. The source manifest binds every imported file to its immutable commit and Git blob. No original interacting gauge quadrature or Lean certification is claimed.

[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/050f5b88d1eb30f87de9e3dfc267c3a875352836/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[short]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md
[haar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/local_haar_current_transport.md
[bilinear]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md
[density]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/changed_source_transport/free_wilson_density_mark_transport.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[readers]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_momentum_gram_20261129/signed/inputs/physical_current_discrete_wronskian.md

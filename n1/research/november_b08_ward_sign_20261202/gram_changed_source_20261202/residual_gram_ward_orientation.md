# Complete Gram residuals and the original Ward orientation

Task cliff40-16, Issue [150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150), PR292. Human operator: 李博滔. Author: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`. The running-coupling interpolation and the exact reader-weighted criterion in Section 6 were contributed by `/root`; the latter was independently derived by the author. Distinct review is recorded separately. Input project main is `2bc49aaff6fcbe8e9540c05a3938772989327073`; current source packet is `2c176c5f0366f673052eabea30a6cc0397d39f59`.

**Result.** A complete finite positive transfer can have an arbitrarily small heavy-source residual relative to its entire complex source Gram, a negative numerator in its fixed-period large-coupling limit, and a positive original numerator on `beta=4 log N`. A bounded variant retains a strictly positive current Wronskian at every positive coupling and makes the residual small even relative to the entire four-reader Gram. The exact positive reader weight in Section 6 identifies an additional sufficient signed inequality on the original theory. That inequality is not proved here for Wilson fields.

The examples are finite transfer algebra, not compact Wilson gauge integrals or Gaussian-density realizations. They leave every state of their declared two-mode Fock space and every original spinor output in place. No state, thermal orientation, source output, or term of an original Wilson field integral is removed. They establish a limitation of an inference, not a physical sign prediction, a changed mass prescription, or a score increment.

## 1. Immutable source meanings

The original readers, their coherent adjoints and both thermal orientations are [complete longitudinal spectral covariance][reader], equation (3), and [full-spinor endpoint margin][spinor], equations (2)–(3). The original complete source map and ordinary antiperiodic trace are [source transfer][source], equations (4), (9), and (20)–(24). The complete complex current Gram, its finite-volume floor, and separate electric/magnetic coherent adjoints are [the source-plane theorem][plane], equations (2), (3), (3a), and Section 2. The explicit original Clifford frame is also fixed by that packet's hash-bound `original_frame` calculation [frame]. The negative heavy coefficient is exactly `3/4`, from [native heavy-spin residual][heavy], equations (3), (6), and (8). That reduction retains the complete spatial Wilson–Dirac source, transported-curvature differences and all required contacts.

For the November normalization donor, [Calibration.lean][calibration], `SourceRead.TaperHol.test` and `Calibration.Transported`, tests the marked/unmarked density ratio and carries the marked density on the same run. This supplies the normalization discipline: the same vacuum and the original marked source must be used. It supplies no Wilson–Majorana sign, no relative source inequality, and no transfer identification for the examples below. All nine cited file blobs, hashes and declaration locations are in [the source manifest](residual_gram_ward_sources.json).

## 2. Four complete spinor outputs on the full two-mode Fock space

Use every occupation state in the order

\[
 |00\rangle,\quad |01\rangle,\quad |10\rangle,\quad |11\rangle,
 \qquad
 \mathcal T=\operatorname{diag}(1,1/2,1/2,1).
 \tag{1}
\]

The ordinary partition is exactly

\[
 Z_N=\operatorname{Tr}\mathcal T^N=2(1+2^{-N})>0.
 \tag{2}
\]

Keep the native full matrices `gamma_0` and `-C gamma_0`. In the pinned real frame they are Hermitian unitary matrices, the latter is symmetric, and they anticommute. Choose full normalized spinors with their original open output index `a`, denoted `u_{-,a}` and `u_{+,a}`, such that

\[
 \gamma_0u_-=-u_-,\qquad \gamma_0u_+=u_+,
 \qquad
 \{u_-,u_+,(-C\gamma_0)u_-,(-C\gamma_0)u_+\}
 \text{ is a complete orthonormal four-spinor frame}.
 \tag{3}
\]

The checker supplies exact rational vectors in this original frame and verifies all sixteen inner products; all components of all four vectors are nonzero. Their numerical components are unnecessary in the proof. Equations (1)–(3) specify a complete finite model, rather than a restriction of a Wilson spinor or a physical state space.

For `3|N`, `N>=36` and `beta>0`, define the complete odd marks by

\[
\begin{aligned}
 T_{\chi^E_a}={}&\frac1N\left[
 u_{-,a}|00\rangle\langle01|
 +((-C\gamma_0)u_-)_a|01\rangle\langle00|\right],\\
 T_{\chi^B_a}={}&-\frac{2N}{N+\beta}T_{\chi^E_a}
 +u_{+,a}|11\rangle\langle10|
 +((-C\gamma_0)u_+)_a|10\rangle\langle11|.
\end{aligned}
\tag{4}
\]

Every output satisfies the exact original coherent law

\[
 T_{\chi^E_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^E_b},
 \qquad
 T_{\chi^B_a}^{\dagger}=(-C\gamma_0)_{ab}T_{\chi^B_b}.
 \tag{5}
\]

All four states contribute to (2), and all four source outputs are nonzero. The marks are odd under `diag(1,-1,-1,1)`. Spatial inversion can be represented by `diag(1,i,-i,1)`: its square is that fermion parity, it commutes with (1), and conjugation sends each full source mark to `i gamma_0` times the mark. Thus the opposite-spin assignments in (3) respect the original full spatial-parity transformation law.

The exact centered derivative of a marked column is

\[
 \partial_0^c T_{\Phi_a}
 =\frac12\left(\mathcal T T_{\Phi_a}\mathcal T^{-1}
                    -\mathcal T^{-1}T_{\Phi_a}\mathcal T\right).
 \tag{6}
\]

It has multiplier `+3/4` on the two displayed even-to-odd matrix elements and `-3/4` on their coherent reverses. This sign also follows by taking the adjoint of the later marked stencil in the original trace. The derivative and multiplication by `gamma_0` each change the sign of the coherent adjunction rule; that sign is checked separately. Equation (6) is an ordinary bounded finite matrix here. Section 6 justifies its complete marked domain in the original infinite transfer Hilbert space.

## 3. The full Gram inequality and the original two independent reads

Use exactly the original normalization

\[
 \langle\Phi,\Psi\rangle_t
 =\frac1{N^3Z_N}\sum_a\operatorname{Tr}
 [\mathcal T^{N-t-2}T_{\Phi_a}^{\dagger}
                      \mathcal T^{t-2}T_{\Psi_a}],
 \qquad t=N/3.
 \tag{7}
\]

On each positive-gap pair the original folded weight is the same positive number

\[
 w_{rs}=\frac{2^{-(t-2)}+2^{-(N-t-2)}}{N^3Z_N},
 \qquad
 \tanh\left(\frac{t\log2}{2}\right)=\frac{2^t-1}{2^t+1}.
 \tag{8}
\]

Both terms in (8) are retained. Equal-state and other matrix entries remain in the complete trace; their source coefficients are zero in this declared model.

The electric heavy residual is zero. The magnetic residual
`(partial_0^c-3 gamma_0/4)chi^B` has forward coefficient
`-3u_-/(N+beta)` on the first pair and the corresponding derivative coherent reverse. Consequently, for **every complex** `v_1,v_2`,

\[
\begin{aligned}
 &\left\|v_1(\partial_0^c+\tfrac34\gamma_0)\chi^E
       +v_2(\partial_0^c-\tfrac34\gamma_0)\chi^B\right\|_t^2
 =w_{rs}\frac9{(N+\beta)^2}|v_2|^2,\\
 &\|v_1\chi^E+v_2\chi^B\|_t^2
 =w_{rs}\left[
  \frac1{N^2}\left|v_1-\frac{2N}{N+\beta}v_2\right|^2+|v_2|^2\right].
\end{aligned}
\tag{9}
\]

The exact relative operator norm is therefore `3/(N+beta)`, with equality when `v_1=2Nv_2/(N+beta)`. This is an inequality for the complete complex Gram, including its minimizing coefficient combinations.

Set the original current marks by their exact identities

\[
 T_{\chi_a}=T_{\chi^E_a}+T_{\chi^B_a},\qquad
 T_{T_{0,a}}=\gamma_{0,ab}T_{\chi^E_b},\qquad
 T_{S_{0,a}}=\gamma_{0,ab}(T_{\chi^B_b}-T_{\chi^E_b}).
 \tag{10}
\]

Apply the original two readers before taking any determinant. Direct evaluation of the full traces gives

\[
\begin{aligned}
 c_2={}&w_{rs}\left[1+\frac{(\beta-N)^2}{N^2(N+\beta)^2}\right],\\
 c_1={}&-w_{rs}\frac{2^t-1}{2^t+1}
              \left[1-\frac{(\beta-N)^2}{N^2(N+\beta)^2}\right],\\
 \partial_0^c c_2={}&-\frac34w_{rs}\frac{2^t-1}{2^t+1}
              \left[1+\frac{(\beta-N)^2}{N^2(N+\beta)^2}\right],\\
 \partial_0^c c_1={}&\frac34w_{rs}
              \left[1-\frac{(\beta-N)^2}{N^2(N+\beta)^2}\right],\\
 \tau_1={}&-\frac34w_{rs}\frac{2^t-1}{2^t+1}
                     \frac{\beta-N}{N^2(N+\beta)},\\
 \tau_2={}&-\frac34w_{rs}\frac{\beta-N}{N^2(N+\beta)}.
\end{aligned}
\tag{11}
\]

In particular `s_1=partial_0^c c_2-2 tau_1` and
`s_2=partial_0^c c_1-2 tau_2`. The original products of two independently integrated readings give

\[
\boxed{\begin{aligned}
 \frac{P}{Z_N^2}
 &=s_2\tau_1-s_1\tau_2
   =\frac98w_{rs}^2\frac{2^t-1}{2^t+1}
                  \frac{N-\beta}{N^2(N+\beta)},\\
 \frac{\widehat\delta}{Z_N^2}
 &=c_1\tau_2-c_2\tau_1
   =\frac32w_{rs}^2\frac{2^t-1}{2^t+1}
                  \frac{\beta-N}{N^2(N+\beta)}.
\end{aligned}}
\tag{12}
\]

The checker computes `s_i` using (10), verifies the centered stencil from the three full clock traces, and separately expands the two products over all `16 times 16` independent ordered state pairs. Equation (12) is not a matched-transition or single-history expectation.

At every fixed admitted period, the numerator is negative for every `beta>N`. It is positive at `beta=4 log N` for every admitted period. Indeed `exp(4)>36`, certified by its first nine positive Taylor terms, gives `36-4 log36>0`. The exact bound

\[
 (N+3)-4\log(N+3)-[N-4\log N]
 \ge3-12/N>0
 \tag{13}
\]

propagates the inequality on every admitted period. There is no coupling-dependent transfer gap in this example: the gap is always exactly `log2`. The changing orientation is in the complete source Gram.

## 4. Bounded marks, all four reader directions, and strict Wronskian

For (4), the exact relative norm on the enlarged plane

\[
 v_1\chi^E+v_2\chi^B+v_3\gamma_0\chi^E+v_4\gamma_0\chi^B
 \tag{14}
\]

is `3 times 2^(N/6)/(N+beta)`. To check this, the two combinations of `v_1,v_3` can cancel the first-pair original source separately in both orientations. The remaining second-pair source and the first-pair residual then have opposite arc weights, whose ratio is exactly `2^(N/3)`. Equality occurs at `v_1=2Nv_2/(N+beta)`, `v_3=2Nv_4/(N+beta)`, `v_2=v_4`. Thus two-direction control alone cannot be promoted to four-direction control.

There is also a bounded version for which even the entire four-direction residual tends to zero. Replace the electric coefficient `1/N` in (4) by `2^(-N)` and its first magnetic coefficient consistently by `-2N 2^(-N)/(N+beta)`. Retain the second pair unchanged. Add the following complete magnetic pair:

\[
 2^{-N}\left[
 ((-C\gamma_0)u_+)_a|11\rangle\langle01|
 +u_{+,a}|01\rangle\langle11|\right].
 \tag{15}
\]

This uses the same four Fock states, the same original Clifford matrices, the same coherent law and the same spatial inversion. The complete quartet (3) still occurs. Every source operator remains bounded by an absolute constant; no exponentially large magnetic mark is introduced.

For arbitrary four complex coefficients in (14), the exact squared residual-to-source Gram norm is

\[
 \frac94\left[1+\left(\frac{2N}{N+\beta}\right)^2\right]
       \frac{2^{-2N}}{2^{-N/3}+2^{-2N}}
 \le\frac{45}{4}\,2^{-5N/3}.
 \tag{16}
\]

The same coefficient combinations as above attain equality in the first expression. To verify optimality directly, cancel the first-pair source in each orientation. The remaining source has squared weights `2^(-N/3)+2^(-2N)` relative to the larger arc, whereas the residual has squared weight `(9/4)[1+(2N/(N+beta))^2]2^(-2N)`. The other orientation gives the smaller ratio. This is also checked as an exact positive-semidefinite four-by-four matrix inequality and an equality vector, so it holds for all complex coefficients.

The extra pair (15) contributes to the full current norm but not to the electric/full mixed row. Its contributions cancel in each original determinant. The inherited current Wronskian is exactly `W=c_1 partial_0^c c_1-c_2 partial_0^c c_2`. Thus

\[
\boxed{\begin{aligned}
 \frac{P}{Z_N^2}
 &=\frac98w_{rs}^2\frac{2^t-1}{2^t+1}
                  \frac{N-\beta}{N+\beta}\,2^{-2N},\\
 \frac{\widehat\delta}{Z_N^2}
 &=\frac32w_{rs}^2\frac{2^t-1}{2^t+1}
                  \frac{\beta-N}{N+\beta}\,2^{-2N},\\
 W&=3w_{rs}^2\frac{2^t-1}{2^t+1}
       \left[1+\left(\frac{\beta-N}{N+\beta}\right)^2\right]2^{-2N}>0.
\end{aligned}}
\tag{17}
\]

Both reflected norms `(c_2+c_1)/2` and `(c_2-c_1)/2` are strictly positive. At `beta=N` the two original determinants vanish, while the complete source Gram and `W` stay strictly positive. Away from that common zero the original quotient is exactly `P/widehat delta=-3/4`; the common zero is not declared an admissible critical mass.

Equations (16)–(17) give the stronger limitation: arbitrarily small complete four-reader Gram residuals, strict source Gram, positive reflected norms, strict Wronskian, and a negative fixed-period limiting orientation still do not imply a negative numerator on the logarithmic ray.

## 5. The numerical size of the original Gram floor does not exclude the example

For (15), the unpropagated four-source Gram consists of two equal blocks. Each block is

\[
 2\begin{pmatrix}
 2^{-2N}&-\dfrac{2N}{N+\beta}2^{-2N}\\
 -\dfrac{2N}{N+\beta}2^{-2N}
 &1+\left[1+\left(\dfrac{2N}{N+\beta}\right)^2\right]2^{-2N}
 \end{pmatrix}.
 \tag{18}
\]

Its determinant is `4 times 2^(-2N)(1+2^(-2N))`, its trace is at most `14`, and its least eigenvalue is greater than `2^(-2N)/4`. Since `I<=mathcal T^(-1)<=2I`, both complete left and right inverse forms are at most twice this short Gram. The full Hamiltonian has exactly the energies `0,log2,log2,0`, so each normalized arc energy moment is at most `log2`.

In the physical normalization (7), the smaller arc weight and `Z_N<4` give the complete lower bound

\[
 \left\|v_1\chi^E+v_2\chi^B+v_3\gamma_0\chi^E
                         +v_4\gamma_0\chi^B\right\|_t^2
 >\frac{2^{-8N/3}}{4N^3}\sum_{j=1}^4|v_j|^2
 >e^{-8N}\sum_{j=1}^4|v_j|^2.
 \tag{19}
\]

For `beta>=1` this exceeds `exp(-2640 N^4) beta^(-80 N^4)` times the coefficient norm. The short lower bound likewise exceeds `exp(-2400 N^3) beta^(-80 N^3)`, and the upper and inverse bounds `14` and `28` are smaller than `exp(200 N^3)`. These comparisons use `log2<1`, `log4<2`, `log N<=N`, and `N>=36`.

Thus the explicit numerical Gram, inverse and transfer-energy budgets in the source-plane theorem cannot by themselves exclude the example. This statement does not identify its four-state transfer with the Wilson gauge convolution or claim that it satisfies additional microscopic Wilson identities. In particular no claim about an interacting plaquette distribution is inferred from it.

## 6. Exact reader-weighted criterion for the complete heavy residual

This section applies directly to the original full marked transfer space. It is an algebraic sufficient criterion, not an estimate of its missing physical premise. Keep every ordered transfer pair, all momenta, all spinor outputs, both arc weights and the original signed vacuum. On this weighted Hilbert space the centered marked derivative has the real multiplier

\[
 \frac12\left(\frac{\lambda_r}{\lambda_s}
                   -\frac{\lambda_s}{\lambda_r}\right).
 \tag{20}
\]

At the intended mass `m=-1/2`, the original hopping parameter is exactly `kappa=1/7`, inside the source-transfer theorem's complete domain `0<kappa<1/6`. The reader identities used here are its finite transfer algebra; no small-mass asymptotic estimate is extended beyond its original domain.

It is selfadjoint and commutes with the full `gamma_0`. The full current and its derivative belong to the required domains: the derivative squared norm is exactly

\[
 \|\partial_0^c\chi\|_t^2
 =\frac14\left[
 \langle\chi,\chi\rangle_{t+2}
 +\langle\chi,\chi\rangle_{t-2}
 -2\langle\chi,\chi\rangle_t\right].
 \tag{21}
\]

All arc exponents in these three traces are at least `8` for `N>=36`. The original Hilbert–Schmidt marked-source bounds and bounded transfer make them finite. No bounded inverse of the physical transfer is assumed. Gamma multiplication preserves these complete domains. The original stencil and its coherent reverse, including their signs, are essential in (20)–(21).

Use the inherited positive derivative-current reading `G_+=-partial_0^c c_2`. The native full reads are

\[
\begin{aligned}
 \langle\chi,\partial_0^c\chi\rangle_t&=-G_+,\qquad
 \langle\chi,\gamma_0\partial_0^c\chi\rangle_t
       =\partial_0^c c_1,\\
 \tau_1&=\operatorname{Re}\langle\partial_0^c\chi,\chi^E\rangle_t,
 \qquad
 \tau_2=\operatorname{Re}\langle\partial_0^c\chi,
                                      \gamma_0\chi^E\rangle_t.
\end{aligned}
\tag{22}
\]

The complete heavy residual is literally
`partial_0^c chi+(3/4) gamma_0(chi^E-chi^B)`. Its interpretation through the native Wilson identity retains every spatial, curvature, density, cubic and contact contribution needed to represent this same full mark. Solving this identity for the electric column and substituting (22) gives the exact equation

\[
\boxed{\begin{aligned}
 \frac32\frac{P}{Z_N^2}
 ={}&-\langle\partial_0^c\chi,
       [G_+I+(\partial_0^c c_1)\gamma_0]\partial_0^c\chi\rangle_t\\
 &+\operatorname{Re}\left\langle\partial_0^c\chi,
       [G_+I+(\partial_0^c c_1)\gamma_0]
       [\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)]
                                           \right\rangle_t.
\end{aligned}}
\tag{23}
\]

The only cancelled term is exactly
`G_+(partial_0^c c_1)+(partial_0^c c_1)(-G_+)=0`. This cancels complete integrated rows, and does not match the two histories in the determinant.

Suppose the actual original slopes obey `G_+>|partial_0^c c_1|`. Then the full matrix weight in (23) is strictly positive. Its two other exact pairings are

\[
\begin{aligned}
 \langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]\chi\rangle_t&=W,\\
 \langle\chi,[G_+I+(\partial_0^c c_1)\gamma_0]
                               \partial_0^c\chi\rangle_t
 &=-[G_+^2-(\partial_0^c c_1)^2].
\end{aligned}
\tag{24}
\]

A strictly smaller squared norm of the complete residual than of `partial_0^c chi` in this **same weight** already makes (23) strictly negative by Cauchy–Schwarz. The coefficient one in this norm comparison is sharp for unrestricted complete Hilbert-space vectors: equality is attained when the residual is the derivative itself.

There is a sufficient test using only an upper residual bound and the original scalar readers. For a real tolerance `epsilon>=0`, if

\[
\begin{aligned}
 &\left\langle\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B),
 [G_+I+(\partial_0^c c_1)\gamma_0]
 [\partial_0^c\chi+\tfrac34\gamma_0(\chi^E-\chi^B)]\right\rangle_t
 \le\epsilon^2 W,\\
 &\epsilon W<G_+^2-(\partial_0^c c_1)^2,
\end{aligned}
\tag{25}
\]

then

\[
\boxed{
 \frac{P}{Z_N^2}
 \le-\frac23\,
 \frac{G_+^2-(\partial_0^c c_1)^2}{W}
 \left[G_+^2-(\partial_0^c c_1)^2-\epsilon W\right]<0.}
\tag{26}
\]

For completeness, (24) and Cauchy–Schwarz bound the first positive squared norm in (23) below by `[G_+^2-(partial_0^c c_1)^2]^2/W`. If its square root is denoted only inside this sentence, (23) is bounded above by minus its square plus `epsilon sqrt(W)` times it. This scalar function decreases once that square root exceeds `epsilon sqrt(W)/2`; the second inequality in (25) puts the proved lower endpoint beyond that point. Substitution gives (26), including its exact factor `2/3`.

This weight acts on the entire spinor. Its positive square root is a real linear combination of `I` and `gamma_0`, with coefficients

\[
 \frac{\sqrt{G_++\partial_0^c c_1}+\sqrt{G_+-\partial_0^c c_1}}2,
 \qquad
 \frac{\sqrt{G_++\partial_0^c c_1}-\sqrt{G_+-\partial_0^c c_1}}2.
 \tag{27}
\]

Consequently a genuine source-relative estimate available on the whole four-reader plane can be applied to this weight. Neither a two-source Gram floor nor a small unweighted four-source residual removes the original slope condition or the signed scale in (25). In the complete examples above, the positive-numerator cases fail the required weighted criterion. The checker verifies (23)–(26) by direct full traces, including negative-numerator cases where the sufficient condition is satisfied.

## 7. Scope, distinction and exact replay

The earlier [same-density Gaussian obstruction][gaussian] concerns cubic versus elementary source transport, and makes no Ward-orientation construction. The earlier [logarithmic-ray orientation obstruction][ray] changes the two channel energies by opposite coupling-dependent shifts. Here the complete transfer spectrum is fixed, the original coherent four-spinor readers are evaluated literally, and the complete residual-to-Gram constants are computed for every complex coefficient. The strengthened bounded example also retains strict `W` through the crossover. These are distinct conclusions.

Run the standard-library replay from this directory:

```sh
python3 -I -B verify_residual_gram_ward_orientation.py \
  --source-cache /workspace/scratch/5efe8a5d4b15/source-cache \
  --output residual_gram_ward_receipt.json
```

The finite calculations verify the full original matrices, all four outputs, coherent derivative signs, spatial inversion, both arcs, all complex Gram inequalities by exact semidefinite factorizations, the equality vectors, original current identities, independent history products, and the reader-weighted criterion. The all-period statements follow from equations (9), (12)–(19), and (23)–(26), not from a sampled period list. The source manifest binds the complete immutable bytes. No previous packet or scoring file is modified.

Executed receipt: **4,272 exact assertions, 60 complete finite fixtures, 15,360 independent ordered history pairs, and nine immutable source blobs**. Source hashes are checked independently in both Git-blob and SHA-256 conventions. The finite fixtures include both signs, the retained common zero, all three source families, and nonvacuous cases of the sufficient bound (26).

The remaining physical task is to establish the actual slope and weighted complete-residual inequalities at the required mass and coupling, or another unchanged full-criterion route. This packet proves neither. In particular it requests no milestone or score credit.

[reader]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/spectral/complete_longitudinal_spectral_covariance.md
[spinor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/full_spinor_endpoint_margin.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_longitudinal_20261130/haar/inputs/source_transfer_theorem.md
[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/050f5b88d1eb30f87de9e3dfc267c3a875352836/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[frame]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/050f5b88d1eb30f87de9e3dfc267c3a875352836/n1/research/november_b08_ward_sign_20261202/verify_negative_mass_source_plane_coercivity.py
[heavy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/native_heavy_spin_residual.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean
[gaussian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2c176c5f0366f673052eabea30a6cc0397d39f59/n1/research/november_b08_ward_sign_20261202/gaussian_slice_source_comparison_obstruction.md
[ray]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/30ef9cafee079b2ccc0cee05feab63dc65b0faeb/n1/research/openai_november_reproduction_20261201/rg/WARD_LOG_RAY_ORIENTATION_OBSTRUCTION.md

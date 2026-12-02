# Complete electric/magnetic source-plane coercivity on the mass search interval

**Correction, 2 December 2026.** The mixed-overlap calculation in
equations (11)–(13) below uses incompatible Clifford and coherent-source
frames. In the consistent native frame the full adjoint electric and
magnetic filled-state vectors have disjoint output supports, so their
mixed product vanishes pointwise. The two diagonal overlaps and scalar
Haar estimates are unchanged. The [native spin-frame correction](reader_slope_20261202/native_reader_frame_correction.md)
supplies the complete corrected two-Cauchy argument and its extension
to all four reader coefficients, with the same numerical floors.
The historical calculation is retained below; older receipts bind its
immutable input bytes and do not certify the superseded mixed formula.

Task cliff40-16, original Wilson–Majorana B08.3, Issue #150. Human operator: 李博滔. Source-plane derivation: ChatGPT GPT-6 Astra Pro, `/root/ward_mass`; quantitative physical Gram-floor contribution: ChatGPT GPT-6 Astra Pro, `/root`, independently checked by the source-plane author and mathematical reviewer. Input PR #292 is `9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad`; the complete-current donor files are read at `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`. This is a new uniform estimate for the whole original complex electric/magnetic source plane. It does not prove the negative Ward sign or change a score.

## 1. Exact statement

Keep the original gauge weight, signed Majorana orientation, complete physical Hilbert space, canonical source normalization, all four spinor outputs, all clover leaves and the antiperiodic temporal seam. Throughout,

\[
 3\mid N,\quad N\ge36,\quad t=N/3,\quad
 -\frac34\le m\le\frac1{2592},\quad \beta\ge1.
 \tag{1}
\]

For arbitrary complex coefficients `v_1,v_2`, take the actual marked source `v_1 chi^E+v_2 chi^B`; both component currents are the original complete currents. The coefficients may depend on the cutoff. The following short-time bounds hold uniformly:

\[
\boxed{\begin{aligned}
 e^{-2400N^3}\beta^{-80N^3}(|v_1|^2+|v_2|^2)
 &\le\sum_a\|v_1T_{\chi^E_a}+v_2T_{\chi^B_a}\|_2^2\\
 &\le e^{200N^3}(|v_1|^2+|v_2|^2),\\
 \sum_a\|T^{-1/2}(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})\|_2^2
 &\le e^{200N^3}(|v_1|^2+|v_2|^2),\\
 \sum_a\|(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})T^{-1/2}\|_2^2
 &\le e^{200N^3}(|v_1|^2+|v_2|^2).
\end{aligned}}
\tag{2}
\]

The inverse products are the closed Hilbert–Schmidt extensions proved below. They do not presume a bounded inverse of the physical transfer.

Use the inherited complete source-plane thermal form

\[
 \langle\Phi,\Psi\rangle_t
 =\frac1{N^3Z_N}\sum_a\operatorname{Tr}
 \left[T^{N-t-2}T_{\Phi_a}^{\dagger}T^{t-2}T_{\Psi_a}\right],
 \qquad \Phi,\Psi\in\operatorname{span}_{\mathbb C}\{\chi^E,\chi^B\}.
 \tag{3}
\]

Its two-by-two Gram matrix obeys the following explicit floor in the original physical normalization:

\[
 \boxed{\langle\Phi,\Phi\rangle_t
 \ge e^{-2640N^4}\beta^{-80N^4}(|v_1|^2+|v_2|^2).}
 \tag{3a}
\]

In particular it is strictly positive definite at every parameter in (1). For every nonzero original source in this plane, the sum of the left and right normalized transfer-energy moments is at most

\[
 \boxed{\frac{16}{5}N^3(2640+80\log\beta).}
 \tag{4}
\]

Consequently the actual current-relative kinetic and plaquette estimates of [the negative-mass current theorem][negative] extend uniformly to this entire complex plane, with the explicit constants in Section 7. They hold in its own actual positive Gram form. No lower bound for the long-time ratio of the full-current norm to the separate electric or magnetic norm is asserted.

## 2. Complete current factors and absolute upper budgets

Use the exact canonical notation of [the short-time source theorem][short], equations (4)–(5): `v` without a subscript is the original positive spatial Wilson multiplication, `K` is the product of all original spatial-link Wilson convolutions, `M_g=(vF_m^can)^(1/2)` and `T=M_g K M_g`. For the marked source in (2), the middle expression is exactly

\[
 v_2 vF_m^{\rm can}\!\left[\sum_x\chi^B_a(x)\right]
 +\frac{v_1}{\beta}\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
       \{D_i^j,vF_m^{\rm can}[\lambda_b^j(x)]\}.
 \tag{5}
\]

The full source is `M_g K`, then (5), then `K M_g`. All derivatives act on the complete coefficient: the spatial Wilson weight, full canonical density and original coherent source. In particular every fermionic density derivative and its higher Fock components remain. The canonical/hopping factors cancel exactly as in [short], Section 2.

It suffices to prove (2) when `|v_1|^2+|v_2|^2=1`. Each separate coefficient then has modulus at most one. The proof of [short]'s upper and inverse-form bounds uses the sum of the absolute electric and magnetic coefficient budgets before any cancellation. Its kernel bounds `72N^3 exp(80N^3)` and `2^10 N^3 exp(40N^3)` therefore hold for every (5), rather than following from a norm bound for their sum at `v_1=v_2=1`.

The upper end of (1) extends beyond the printed interval of [negative], so its mass-dependent hypotheses must be checked. The original complete one-particle matrix is `B_m=(1+m)I+W_s`, with `0<=W_s<=6I`. On the entire search interval,

\[
 \frac14I\le B_m\le\left(7+\frac1{2592}\right)I<8I.
 \tag{5a}
\]

Every eigenvalue of the full complementary-occupation factor `det(B_m) Gamma(B_m^(-1))` is a product of unoccupied eigenvalues. It lies between `4^(-6N^3)` and `8^(6N^3)`. Both original pairing factors and their inverses have norm at most `exp(9N^3)`. Congruence therefore gives `exp(-30N^3)I<=F_m^can<=exp(36N^3)I`, using `log 4<2` and `log 8<3`. The complete one-bond relative derivative in [the local Haar theorem][haar] costs `6/(1+m)<=24`, and the sum of the two incident derivatives costs `12/(1+m)<=48`. Thus throughout (1),

\[
 \|F_m^{\rm can}\|,\ \|(F_m^{\rm can})^{-1}\|\le e^{40N^3},
 \quad \|\partial_e F_m^{\rm can}\|\le24e^{40N^3},
 \quad \|D_i^jF_m^{\rm can}\|\le48e^{40N^3}.
 \tag{6}
\]

Thus the same full kernel integrals, including all `2^(6N^3)` canonical states, prove the upper bound `exp(200N^3)` in (2). For the left inverse form, the exact factorization in [short], equation (19), is

\[
 \|T^{-1/2}T_{\Phi_a}\|_2^2
 =\|K^{1/2}\,\text{(5)}_a\,K M_g\|_2^2.
 \tag{7}
\]

The complete polar factor is unitary because both `K^(1/2) M_g` and its adjoint are injective with dense range on the physical space. The right side of (7) is Hilbert–Schmidt by the separate absolute budgets just stated, so it also proves the domain assertion. The right inverse form follows by the original coherent adjoint on every electric and magnetic source, sending the coefficient pair to `conjugate(v_1),conjugate(v_2)`. That pair has the same norm and the same absolute bounds. No equality of a general complex source with its own coherent adjoint is assumed.

This adjoint assertion holds separately for the two sources. In the pinned frame the original unitary row-adjoint matrix `-C gamma_0` is the block matrix with rows `(0,epsilon)` and `(-epsilon,0)`. For every original direction and magnetic plane, direct multiplication gives `-conjugate(gamma_0 gamma_i)(-C gamma_0)=(-C gamma_0)(gamma_0 gamma_i)` and `conjugate(gamma_i gamma_k)(-C gamma_0)=(-C gamma_0)(gamma_i gamma_k)`. The first minus sign is exactly Haar skew adjunction of the complete electric anticommutator. Together with the original coherent order, these identities give `T_(chi^E_a)^dagger=(-C gamma_0)_(ab)T_(chi^E_b)` and the same formula for `chi^B`, including their complete outer factors.

## 3. Two complete physical tests

Use the original fully occupied canonical state `|full>` from [short], containing all `6N^3` modes. It is a physical unit vector and has the exact full-density matrix element one. As in the source, the physical test vector

\[
 M_g^{-1}v^{1/2}|\mathrm{full}\rangle
 =(F_m^{\rm can})^{-1/2}|\mathrm{full}\rangle
 \tag{8}
\]

has squared norm at most `exp(40N^3)`.

Apply the adjoint of the complete (5) to `(K v^(1/2))|full>` and then apply `M_g^(-1)`. For unit coefficient pairs, the sum of the squared norms of these four physical vectors is at most

\[
 2^{24}N^6e^{120N^3}.
 \tag{9}
\]

This is the original absolute calculation: each magnetic row costs at most `36N^3 exp(40N^3)`, and each electric row costs at most `1008N^3 exp(40N^3)` times `v K v^(1/2)`. The four-output bound is `2^12 N^3 exp(40N^3)` times that same scalar. Both source coefficients have modulus at most one, so no destructive or constructive cancellation is used for (9).

The auxiliary magnetic test is the one already used in [short]: apply the adjoint of the complete linear magnetic canonical CAR expression to `|full>` and multiply by `K v^(1/2)`. The auxiliary electric test uses the adjoint of the same complete electric creation coefficient, with its scalar coefficient replaced by

\[
 -\frac1\beta\left[
 (D_i^j\log v)(K v^{1/2})+2D_i^j(K v^{1/2})
 \right]
 \tag{10}
\]

for every original site, direction and color. Both tests sum all four output spinor rows. They are physical because the color-covariant coefficients are contracted with the original adjoint CAR rows. They are test vectors for the unchanged complete mark, not replacement currents.

The full coherent formula shows that the matrix element of the magnetic adjoint on `(K v^(1/2))|full>` against its one-hole tests is `v` times its magnetic test. For the electric adjoint the corresponding coefficient is exactly `v` times (10). Indeed the complete adjoint differentiates its entire coefficient once and its input twice; the derivative of the filled-state density coefficient is zero because that coefficient is exactly one. All higher-hole terms of the full adjoint remain and are orthogonal to these particular test vectors. No occupation state is removed from (5), its norm or its propagation.

The complete four-output Clifford trace gives coefficient two for each matching electric direction, coefficient two for each matching magnetic plane, and the original electric/magnetic mixed coefficient `-2 epsilon_(ik ell)`. Thus the weighted magnetic norm is exactly

\[
 2\int dU\,v(Kv^{1/2})^2
       \sum_{x,j,\,i<k}(F_{ik}^j)^2,
 \tag{11}
\]

and the weighted electric norm is exactly

\[
 \frac8{\beta^2}\sum_{x,i,j}
       \|D_i^j(v^{1/2}K v^{1/2})\|_{L^2(dU)}^2.
 \tag{12}
\]

Here `v^(1/2) K v^(1/2)` means the scalar function obtained by applying `K` to `v^(1/2)` and multiplying by `v^(1/2)`. It is not a trace or a new transfer density.

The electric/magnetic cross inner product, with every output included, is precisely the integral from [short], equation (11):

\[
 \frac2\beta\sum_{x,j,\,i<k,\ell}\epsilon_{ik\ell}
 \int dU\,F_{ik}^j
      D_\ell^j\!\left[v(Kv^{1/2})^2\right]=0.
 \tag{13}
\]

After Haar integration by parts the derivative hits `F_(ik)^j`; every surviving `ell` differs from `i,k`, and the complete four-leaf `(i,k)` clover contains no direction-`ell` link. Its derivative is exactly zero. The reversed cross inner product is the complex conjugate of zero. This is an exact full-spinor support cancellation, not an assumption that two source planes are pointwise orthogonal or a continuum Bianchi identity.

## 4. A positive and quantitative electric overlap

Every `D_i^j` commutes with `K`. Product differentiation, followed by positivity of the full convolution on the complete kinematic space, gives

\[
\begin{aligned}
 &\sum_{x,i,j}\int dU\,
 D_i^j(v^{1/2}K v^{1/2})\,
                 \frac{D_i^jv^{1/2}}{v^{1/2}}\\
 &\quad=\sum_{x,i,j}\int dU\,
 \frac{Kv^{1/2}}{v^{1/2}}|D_i^jv^{1/2}|^2
 +\sum_{x,i,j}\langle D_i^jv^{1/2},K D_i^jv^{1/2}\rangle
 \\&\quad\ge\sum_{x,i,j}\int dU\,
 \frac{Kv^{1/2}}{v^{1/2}}|D_i^jv^{1/2}|^2.
\end{aligned}
\tag{14}
\]

The functions in (14) are real and smooth, and `v>0` at every finite parameter. The last inner products are nonnegative without a representation truncation. The existing bound `|D_i^j log v|<=4 beta` implies

\[
 \sum_{x,i,j}\left\|\frac{D_i^jv^{1/2}}{v^{1/2}}\right\|_2^2
 \le36\beta^2N^3.
 \tag{15}
\]

For a concrete lower bound on the last integral of (14), use the original displaced-link cap of [short], Section 4. The exceptional direction-one link has center `exp[i sigma_3/(16 sqrt(beta))]`; all other spatial links have identity centers. Every radius is `1/(1024 sqrt(beta))`. Let `E` denote the existing original spatial energy, so `v=exp(-beta E)`.

At these centers, take `D_1^3` based at the exceptional link's origin. Its outgoing derivative is exactly `-2 sin(1/(16 sqrt(beta)))`: four original spatial plaquettes each contribute `-sin(1/(16 sqrt(beta)))/2`. Its incoming bond lies one step backward along the same direction. None of that bond's four spatial plaquettes contains the exceptional link, so the incoming action derivative is exactly zero at the center. This checks the full `L_e+R_b` operator.

Under the stated simultaneous link perturbations, each differentiated plaquette has variation at most twice the common radius. There are eight possible plaquettes from the outgoing and incoming bonds, giving variation at most sixteen times that radius. Since `sin u>=u/2` on `[0,1]`, throughout this full cap

\[
 |D_1^3 E|\ge\frac1{16\sqrt\beta}
                 -\frac1{64\sqrt\beta}
 \ge\frac1{32\sqrt\beta}.
 \tag{16}
\]

Every link ball has normalized Haar measure at least `2^(-36) beta^(-3/2)`. The exact original weight bounds from [short], equation (13), imply that on the outer cap

\[
 v^{1/2}K v^{1/2}
 \ge e^{-N^3}
       (2^{-36}\beta^{-3/2})^{3N^3}.
 \tag{17}
\]

In fact the exponent before this weakening is `-(51/128)N^3`. Keep just the positive integrand of (14) associated with the derivative in (16), and use `D v^(1/2)=-(beta/2)(D E)v^(1/2)`. Integrating the entire outer cap gives

\[
 \sum_{x,i,j}\int dU\,
 \frac{Kv^{1/2}}{v^{1/2}}|D_i^jv^{1/2}|^2
 \ge\frac\beta{4096}e^{-N^3}
              (2^{-36}\beta^{-3/2})^{6N^3}.
 \tag{18}
\]

Cauchy–Schwarz in (14), with (15), now proves the following lower bound for the entire positive electric overlap (12):

\[
\begin{aligned}
 \frac8{\beta^2}\sum_{x,i,j}
 \|D_i^j(v^{1/2}K v^{1/2})\|_2^2
 &\ge\frac{2^{-23}}{9N^3}\,
 e^{-2N^3}2^{-432N^3}\beta^{-18N^3-2}\\
 &\ge e^{-462N^3}\beta^{-20N^3}.
\end{aligned}
\tag{19}
\]

For the last inequality use `log 2<1`, `log 9<3`, `log(N^3)<=N^3`, `N^3>=1` and `beta>=1`. The original magnetic overlap (11) is at least `exp(-340N^3) beta^(-15N^3)`. Consequently their diagonal weighted Gram, with the exact cross cancellation (13), is at least

\[
 e^{-500N^3}\beta^{-20N^3}I_2.
 \tag{20}
\]

No many-time Pfaffian sign has entered this positive auxiliary test calculation. The current being tested is still the full signed physical source mark (5).

## 5. Inverse smoothing and all outer factors

The magnetic tests have the already proved total inverse-form bound `2^42 N^6 lambda_0^(3N^3)`. For the electric tests, split (10) into its displayed force term and derivative term, keeping both.

The coefficient `(D_i^j log v)/beta=-D_i^j E` is a sum of at most eight differentiated fundamental plaquettes. Each consists of four distinct original links and one original generator of norm `1/2`. The complete one-link estimate in [short], equation (15), gives

\[
 \|K^{-1/2}U_e^{\pm1}K\|\le16\sqrt{\lambda_0}.
 \tag{21}
\]

Move only each scalar link convolution past the other links, preserving the matrix order in the leaf. Apply (21) to all four links and `||K_e^(1/2)||=sqrt(lambda_0)` elsewhere. The complete trace coefficient of each differentiated plaquette costs at most `16^4/2`. Hence the force term of (10), after `K^(-1/2)`, has norm at most `4*16^4 lambda_0^(3N^3/2)` for each site-direction-color occurrence.

For the derivative term, the exact commutation gives

\[
 K^{-1/2}D_i^j(Kv^{1/2})=K^{1/2}D_i^jv^{1/2},
 \qquad \|D_i^jv^{1/2}\|_2\le2\beta.
 \tag{22}
\]

Its coefficient `2/beta` therefore costs at most `4 lambda_0^(3N^3/2)`. Each complete electric CAR creation coefficient has four-output Euclidean norm `sqrt(2)`. There are `9N^3` site-direction-color occurrences. Since `4(16^4+1)<2^19` and `9 sqrt(2)<16`, the sum of squared inverse-form norms of all electric test rows is at most

\[
 2^{46}N^6\lambda_0^{3N^3}.
 \tag{23}
\]

For a unit complex source pair use the same conjugate coefficients to combine the two tests. Cauchy–Schwarz in this two-dimensional coefficient space and (23) bound the total inverse-form norm by `(2^46+2^42)N^6`, hence by `2^50 N^6`. This proves the domain assertion for these full physical tests. The four-link calculation uses one full smoothing factor on every link; it does not pretend that arbitrary half-conjugated link products are bounded unitaries.

The exact first test pairing is the weighted Gram from (20). Pair it with the full adjoint-(5) vectors through `K^(-1/2)` and `K^(1/2)`. The second test pairing is

\[
 \sum_a\|K^{1/2}\,\text{(5)}_a^{\dagger}
                 (Kv^{1/2})|\mathrm{full}\rangle\|^2,
 \tag{24}
\]

which equals the matrix element of the complete `T_(Phi_a)=M_g K (5)_a K M_g` between (8) and the four vectors defining (9). Thus both outer `M_g` factors and both `K` factors are retained.

The same two Cauchy–Schwarz steps as [short], now with (20) and (23), give for unit source pairs

\[
\begin{aligned}
 \sum_a\|T_{\Phi_a}\|_2^2
 &\ge\frac{e^{-2000N^3}\beta^{-80N^3}}
              {(2^{50}N^6)^2 e^{40N^3}
                        (2^{24}N^6e^{120N^3})}\\
 &=2^{-124}N^{-18}e^{-2160N^3}\beta^{-80N^3}
 \ge e^{-2400N^3}\beta^{-80N^3}.
\end{aligned}
\tag{25}
\]

This proves the lower bound in (2). Homogeneity restores arbitrary coefficient pairs. In particular no nonzero complex combination of the complete electric and magnetic sources vanishes as a physical marked operator.

## 6. The actual thermal Gram and both source-energy moments

The exact norm identity corresponding to (3) is

\[
 N^3Z_N\langle\Phi,\Phi\rangle_t
 =\sum_a\|T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}\|_2^2.
 \tag{26}
\]

Injectivity of the original positive transfer and (25) make (26) strictly positive for every nonzero complex pair. Jensen applied separately to the complete left and right inverse moments in (2), using `||T||_kin<=exp(40N^3)`, bounds each unpropagated logarithmic energy by `N^3(2640+80 log beta)`.

For completeness the subsequent interpolation does not require a complex source to be invariant under coherent adjunction. In the complete positive spectral weights `sum_a |<r,T_(Phi_a)s>|^2`, put the two existing nonnegative energies `-log(lambda_r/||T||_kin)` and `-log(lambda_s/||T||_kin)` into their original exponents `t-2` and `N-t-2`. Exponential tilting cannot increase the mean of that combined exponent: the exact pairwise covariance has sign `(x-y)(exp(-x)-exp(-y))<=0`. The combined exponent is at least `min(t-2,N-t-2)` times the sum of the two energies. Its unpropagated mean is at most `(N-4)N^3(2640+80 log beta)`. Therefore the propagated sum of energy moments is at most

\[
 \frac{N-4}{N/3-2}N^3(2640+80\log\beta)
 \le\frac{16}{5}N^3(2640+80\log\beta).
 \tag{27}
\]

All ordered states, equal energies, spatial momenta and both thermal arcs remain. The inverse-form bounds justify each finite moment and the convergent full trace. Equation (27) proves (4).

There is also an explicit finite-cutoff floor for the physical Gram, with its exact partition function. The full kernel `M_g(U) K(U,V) M_g(V)` has operator norm at most `exp(40N^3)` by (6) and `v,K<=1`. Its entire canonical matrix dimension is `2^(6N^3)` and each boundary Haar measure has total mass one. Therefore

\[
 \operatorname{Tr}_{\rm phys}T^2
 \le\operatorname{Tr}_{\rm kin}T^2
 \le2^{6N^3}e^{80N^3}\le e^{86N^3},\qquad
 Z_N=\operatorname{Tr}_{\rm phys}T^N
 \le\|T\|_{\rm kin}^{N-2}e^{86N^3}.
 \tag{27a}
\]

Apply Jensen to the two original arc exponents in the complete unpropagated source weights, using the separate mean bounds `N^3(2640+80 log beta)`. The propagated norm (26) is at least its unpropagated norm times `||T||_kin^(N-4)` and `exp[-2640(N-4)N^3] beta^[-80(N-4)N^3]`. Divide by the actual `N^3 Z_N` using (27a), and keep the remaining factor `||T||_kin^(-2)>=exp(-80N^3)`. Equation (2) gives

\[
\begin{aligned}
 \langle\Phi,\Phi\rangle_t
 &\ge\frac1{N^3}
 e^{-[2566+2640(N-4)]N^3}
 \beta^{-80(N-3)N^3}(|v_1|^2+|v_2|^2)\\
 &\ge e^{-2640N^4}\beta^{-80N^4}(|v_1|^2+|v_2|^2).
\end{aligned}
\tag{27b}
\]

Here `2566=2400+86+80`, `2566+2640(N-4)+1=2640N-7993`, `log(N^3)<=N^3`, and `beta>=1`. This proves (3a). The floor includes all original states and the original signed-law partition function through its exact positive-transfer representation. Its explicit cutoff dependence does not give a cutoff-independent conditioning bound or a relative Ward margin.

## 7. Uniform positive-form bounds on the complete source plane

In the kinetic-centered presentation, transform the entire transfer and every complete source by the same polar unitary used in [negative]. The exact one-link Haar theorem then gives the following upper bound for the normalized expectation of `-log(K_e/lambda_0)` on every column (26):

\[
 \log\frac{54\pi\sqrt e}{25}
 +\frac{6\pi}{1+m}+\frac32\log(1+4\beta)
 +\frac{16}{15}(2640+80\log\beta).
 \tag{28}
\]

The proof's division by `3N^3` uses spatial translations and proper cubic rotations. Both complete sources transform by the same spinor law, so their arbitrary complex linear combination has exactly the required covariance after summing all four outputs. The fundamental half-conjugation squared error is bounded by five times (28) divided by `beta`, plus `4/beta^2`, with the original full auxiliary fundamental factor two. All four half-conjugation directions and link orientations are included.

The positive centered one-link Wilson score of [the complete bilinear theorem][bilinear], equation (17), is bounded on the same whole plane by four times (28) divided by `beta`, plus `1/beta`. This includes the actual pure electric source column and all mixed coefficient directions at this specified kinetic cut.

In the original potential-centered presentation, the full filled-state norm comparison and logarithmic potential inequality of [negative], equations (15)–(18), are unchanged. Inserting (27) yields for every nonzero source in (3)

\[
\boxed{\begin{aligned}
 &\frac{\displaystyle\sum_a\left\|
 \left(1-\tfrac12\operatorname{tr}U_p\right)^{1/2}
 T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}
 \right\|_2^2}{N^3Z_N\langle\Phi,\Phi\rangle_t}\\
 &\quad\le
 \frac{\frac{16935}{2}+6\log(m+7)+3\log1536
                  +\frac{521}{2}\log\beta}{3\beta}.
\end{aligned}}
\tag{29}
\]

The constants are exactly `(16/5)2640+39/2=16935/2` and `(16/5)80+9/2=521/2`. The left side is independently at most two. The corresponding full fundamental plaquette-chord squared form is at most twice (29), with its original factor two in the auxiliary fundamental norm.

Because these inequalities hold for every complex pair, they are inequalities of positive forms relative to the full actual two-by-two Gram (3), not merely bounds for two separate diagonal entries. For example Cauchy–Schwarz in the positive plaquette form gives, for any two complete sources `Phi,Psi` in the plane, the mixed plaquette matrix element at the same cut bounded by the right side of (29) times `sqrt(<Phi,Phi>_t <Psi,Psi>_t)`. The centered score has the identical mixed conclusion with its bound from (28). Fixed unitary matrices acting on the full output spinor, including the two original readout matrices, preserve these bounds. The squared fundamental-error estimate gives its mixed error bound with the square root of its stated constant.

At `m=-1/2`, `beta=4 log N`, the normalized transport-error, centered-score and plaquette bounds tend to zero. The logarithmic moment bound (28) itself grows logarithmically. For example (29) becomes exactly

\[
 \frac{\frac{16935}{2}+6\log(13/2)+3\log1536
               +\frac{521}{2}\log(4\log N)}{12\log N}
 \longrightarrow0.
 \tag{30}
\]

No smallness at the finite prefix follows from these conservative constants.

## 8. Paid source scope and remaining Ward estimate

The improvement over [negative] is that the controlled column is now any complete complex electric/magnetic combination. The theorem supplies the pure electric column and all mixed quadratic forms in the actual source-plane Gram. Its source normalization is the original `Z_N`, and its trace retains all occupations and thermal orientations.

This does not identify an arbitrary ordered electric insertion with that column at the specified cut. The exact centered identity in [bilinear], equation (21), still requires the full polar transformation and operator placement of each term. Its additional differentiated-density column, remaining Haar derivative and associated cubic residual terms are not covered by the source-plane estimate without their own exact source identification and ordered comparison. The complete electric current in (5) already retains its internal density derivative and every higher Fock term. Transported curvature differences in the native heavy-spin residual likewise require their own marked estimates.

Furthermore, (2) is a short-time coefficient-space bound, while (3a) supplies a quantitative finite-cutoff floor for the original long-time Gram. These estimates do not give a cutoff-independent conditioning bound, a uniform bound for `<chi^E,chi^E>_t/<chi,chi>_t`, or a relative Ward margin. Replacing the mixed normalization in Section 7 by the full-current norm alone would require that additional comparison. Both independent physical histories in the original Ward products are unchanged. The actual inequality `P_N(-1/2,4 log N)<0`, the determinant guard and the compatible tuned trajectory are not proved.

## 9. Verification and immutable inputs

The primary November source is [Calibration.lean][calibration] at `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`. Its `SourceRead.TaperHol.test` reads the ratio of the actual marked and unmarked density on the same run; `Calibration.Transported` requires that very marked density to be carried to the common calibration scale. These declarations motivate the source-bearing estimate here: (26) and every bound in Section 7 retain the original Majorana mark and its own original normalization. This note supplies a native Majorana source-plane energy estimate. It does not import a QCD flavor theorem, establish the required transported calibration, or replace that condition with an arbitrary normalization.

The adjacent exact verifier checks the complete canonical filled-state coefficient and its derivative with nonzero pairing, all four output-spinor traces and mixed cancellation coefficients, the complete outgoing/incoming plaquette incidence at the displaced link, its exact force and Lipschitz constants, the positive-gradient identity, full outer-factor algebra, both complex-source inverse-form directions, the interpolation covariance identity and every rational budget. Finite fixtures support those algebraic assertions; the all-volume theorem is the proof above. No interacting Haar quadrature or Lean proof is claimed.

The source manifest pins the complete source files and their Git blobs. Distinct mathematical and source/scope reviews are required before acceptance. All source derivatives and contacts remain in the physical operator even when they are orthogonal to the auxiliary test used to obtain a lower bound.

[short]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md
[negative]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9a2f1dde337c2d8b9cfd75f07f4e14abcaa338ad/n1/research/november_b08_ward_sign_20261202/negative_mass_actual_current_moments.md
[bilinear]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md
[haar]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7e9f165bab5eae628409d158ba6c9ec9f38cc2ce/n1/research/cliff40_20261126/15/b08_complete_current_energy_20261128/current/local_haar_current_transport.md
[calibration]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean

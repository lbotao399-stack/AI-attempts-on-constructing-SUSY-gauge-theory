# Complementary native orientations and completion by the magnetic current

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/linked_orientation.
Task cliff40-15, original Wilson--Majorana B08.3.
Input: PR 212, aadf154f3f196d5ba04925707a48645b90bbc83a,
tree f6f28c28b150fcd827329b49a84d26d7659775fb.
No PR 211 mass-response result is imported.

The prior exact native kernel, its complete force matching and the
degree-thirteen selected-bond integration are inputs. They are not
reproved here. The new calculation joins the complementary orientations
of every positive spatial bond, retaining the derivative of its
transported source. It extracts a scalar multiple of the **complete**
separated current and leaves one explicitly displayed linked mark.
This gives the signed comparison (12) at the actual prescribed
coupling. The remaining mark is not bounded relative to that current;
no original scored leaf is established.

## 1. Original domain and pairing of the two endpoints

Retain
\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta\ge4,\quad\beta_N=4\log N .
\tag{1}
\]

Every fermion mode, spinor output and source order remains.
U,W,V, K, v, F_m^can, T and T_chi have their original meanings
in [1--3]. For a positive spatial bond e=(x,i), reindex the incoming
term at x+e_i onto that same bond. This permutes the original periodic
spatial sum without exchanging any fermionic sources.

Central-link transport gives
\[
\begin{aligned}
W_e(U_e^{-1}W_e+W_e^{-1}V_e)W_e^{-1}
 &=W_eU_e^{-1}+V_eW_e^{-1},\\
W_eU_e^{-1}V_eW_e^{-1}
 &=(W_eU_e^{-1})(V_eW_e^{-1}),\\
V_eU_e^{-1}
 &=(V_eW_e^{-1})(W_eU_e^{-1}).
\end{aligned}
\tag{2}
\]
The last two products have opposite orders. The original adjoint
transport is
\[
W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
=\sum_jT_j\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j .
\tag{3}
\]
This holds in the full Grassmann algebra for every original spinor
index b; the two endpoint fields are not identified. Linearity of
the complete source map at each fixed W retains (2)--(3) inside it.

The traceless part of the anticommutator of two two-by-two matrices
equals the first matrix times the trace of the second plus the
second times the trace of the first, modulo a scalar matrix.
Taking its trace against T_j therefore gives
\[
\begin{aligned}
&\frac12\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{V_eU_e^{-1}
-\frac{I_2(\beta)}{I_1(\beta)}
(W_eU_e^{-1}+V_eW_e^{-1})\right\}\right]
F_m^{\mathrm{can}}[\lambda_b^j(x)]\\
&+\frac12\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{U_e^{-1}V_e
-\frac{I_2(\beta)}{I_1(\beta)}
(U_e^{-1}W_e+W_e^{-1}V_e)\right\}\right]
F_m^{\mathrm{can}}[\lambda_b^j(x+e_i)]\\
={}&\frac12\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{
\left(\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1})
-\frac{I_2(\beta)}{I_1(\beta)}\right)V_eW_e^{-1}
\right.\right.\\[-1mm]
&\hspace{35mm}\left.\left.+
\left(\frac12\operatorname{tr}_{\mathbf2}(V_eW_e^{-1})
-\frac{I_2(\beta)}{I_1(\beta)}\right)W_eU_e^{-1}
\right\}\right]\\
&\hspace{15mm}\times
F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)+
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right]\\
&+\frac14\sum_j\operatorname{tr}_{\mathbf2}\!\left[
T_j\left\{
(V_eW_e^{-1})(W_eU_e^{-1})
-(W_eU_e^{-1})(V_eW_e^{-1})
\right\}\right]\\
&\hspace{15mm}\times
F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)-
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right].
\end{aligned}
\tag{4}
\]

This is an equality of complete Fock-matrix sources. The curvature
commutator pairs with the covariant endpoint difference; the symmetric
curvature pairs with the endpoint sum. Neither is set to zero.
Explicitly split each of the two long products into half their sum
and half their difference. Their anticommutator gives the first
coefficient on the right of (4); their commutator gives the last.
The common adjacent subtraction joins only the endpoint sum.

## 2. The transported source derivative cannot be frozen

The center fields are held fixed under Haar differentiation, but
the transported combination (3) depends on W_e:
\[
\sum_j T_j L_e^k
 \bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
 =
\left[
T_k,\,
W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
\right].
\tag{5}
\]
The bracket is the first ordered product minus the reverse ordered
product. By the product rule and the prior force matching [2,(5)],
\[
\begin{aligned}
&L_e^k\!\left(
vF_m^{\mathrm{can}}\!\left[
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right]\right)\\
={}&vF_m^{\mathrm{can}}\!\left[
L_e^k\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right]\\
&-vF_m^{\mathrm{can}}\!\left[
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\left\{
\beta L_e^k\sum_{p\ \mathrm{spatial}}
\left(1-\frac12\operatorname{tr}_{\mathbf2}W_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda
\right\}\right].
\end{aligned}
\tag{6}
\]
The first right-hand term is the transported-source contact.
The full cubic source in the second is mapped jointly, with its
original c F and F c-dagger orders. This is not differentiation
of a half-conjugated or independently changed source frame.

The contact has the following exact relation to the two long orders:
\[
\begin{aligned}
&\sum_k L_e^k\!\left[
\frac12\operatorname{tr}_{\mathbf2}
(W_eU_e^{-1}+V_eW_e^{-1})\right]\\
&\quad\times\operatorname{tr}_{\mathbf2}\!\left[
(W_eU_e^{-1}+V_eW_e^{-1})
\left[T_k,\,
 W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
\right]\right]\\
&=\frac12\operatorname{tr}_{\mathbf2}\!\left[
\left\{
(W_eU_e^{-1})(V_eW_e^{-1})
-(V_eW_e^{-1})(W_eU_e^{-1})
\right\}
 W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
\right],\\[2mm]
&\sum_k\operatorname{tr}_{\mathbf2}\!\left[
(T_kW_eU_e^{-1}-V_eW_e^{-1}T_k)
\left[T_k,\,
 W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
\right]\right]\\
&=\operatorname{tr}_{\mathbf2}\!\left[
(W_eU_e^{-1}+V_eW_e^{-1})
 W_e\!\left(\sum_jT_j\lambda_b^j(x+e_i)\right)W_e^{-1}
\right].
\end{aligned}
\tag{7}
\]

For the first identity use
sum_k T_k tr(T_k M) = -M/2 + tr(M) I/4; its scalar part
commutes. For the second use
sum_k T_k M T_k = M/4 - tr(M) I/2 and
sum_k T_k^2 = -3I/4. All three original generators are retained.

The first contact converts the outgoing long order into the incoming
one. Freezing it loses exactly this commutator. The second identity
cancels the adjoint source Casimir in the incoming adjacent-source
Laplacian: the source Laplacian is minus twice itself, whereas twice
the mixed derivative is plus twice its pairing. The result has the
correct fundamental Casimir minus three quarters. No charged force
is moved through a physical trace.

## 3. Extracting the full-current part before any estimate

Split the first scalar coefficient in (4) as
\[
\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1})
-\frac{I_2(\beta)}{I_1(\beta)}
=
\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
-\left(1-\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1})\right),
\tag{8}
\]
and similarly for V_eW_e^{-1}. The endpoint sum is exactly the
complete electric-current source after the two orientations are
paired: [1,(10)] has minus one half of its adjacent trace.
Thus the native mark equals minus (1-I_2/I_1) times T_chi^E,
plus the temporal-action and commutator terms retained from (4).

Add the **original magnetic complement before any estimate**.
The whole native mark plus
\((1-I_2(\beta)/I_1(\beta))T_{\chi_a}\) is exactly
the following single operator:
\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}\\
&+(vF_m^{\mathrm{can}})(U)^{1/2}
\int dW\,K(U,W)\,
\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}\\
&\quad\times\Biggl[
-\frac12\operatorname{tr}_{\mathbf2}\!\Biggl[
T_j\Biggl\{
\left(1-\frac12\operatorname{tr}_{\mathbf2}(W_eU_e^{-1})\right)
V_eW_e^{-1}\\
&\hspace{50mm}+
\left(1-\frac12\operatorname{tr}_{\mathbf2}(V_eW_e^{-1})\right)
W_eU_e^{-1}
\Biggr\}\Biggr]\,
v(W)F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)+
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right](W)\\
&\qquad+\frac14\operatorname{tr}_{\mathbf2}\!\Biggl[
T_j\left\{
(V_eW_e^{-1})(W_eU_e^{-1})
-(W_eU_e^{-1})(V_eW_e^{-1})
\right\}\Biggr]\,
v(W)F_m^{\mathrm{can}}\!\left[
\lambda_b^j(x)-
\bigl(\operatorname{Ad}(W_e)\lambda_b(x+e_i)\bigr)^j
\right](W)
\Biggr]\\
&\qquad\qquad\times K(W,V)(vF_m^{\mathrm{can}})(V)^{1/2}.
\end{aligned}
\tag{9}
\]
The first term means the full kernel of T_chi^B at the same U,V.
Its norm is not substituted for that mark. The temporal action,
commutator, endpoint difference and magnetic source stay together.

## 4. Signed comparison at the original thermal cut

Equation (9) is an equality of complete marked kernels before
sewing. Apply [2,section 6] with exactly T^((t-2)/2) on the left,
T^((N-t-2)/2) on the right, the original ordered source placement
and reflected readout. Pair with the complete opposite current,
sum all four original spinor outputs and take the real part.
The denominator is
\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\tag{10}
\]
The original signed native pairing divided by (10) is therefore
minus (1-I_2/I_1), plus the signed pairing with the **entire
operator (9)** divided by the same (10).
The extracted coefficient is scalar exactly because its mark is
the complete current. No bound for the electric-current share,
and no deletion of electric/magnetic interference, is assumed.
The equality also holds with the two original source placements
interchanged in their original ordered positions.
The real Hilbert--Schmidt pairing is one half of the sum of those
two conjugate placements. They are averaged, not added without
that factor: the extracted scalar is -(1-I_2/I_1), whereas an
unaveraged sum would have twice that subtraction. The checker
retains both conjugate traces and their exact factor one half.

The positive Bessel series and its exact recurrence give
\[
\begin{aligned}
\frac{d}{d\beta}\frac{I_2(\beta)}{I_1(\beta)}
&=1-\frac3\beta\frac{I_2(\beta)}{I_1(\beta)}
-\left(\frac{I_2(\beta)}{I_1(\beta)}\right)^2,\\
0<1-\frac{I_2(\beta)}{I_1(\beta)}
&<\frac3{2\beta}\qquad(\beta\ge4).
\end{aligned}
\tag{11}
\]
The ratio is positive by its defining series. For I_2/I_1<1,
the series starts below one at zero; at a hypothetical first upward
crossing its derivative would be -3/beta<0. For
I_2/I_1>1-3/(2 beta), start at beta=3/2, where the latter is zero.
At a first downward crossing the derivative of their difference
would be 3/(4 beta^2)>0. Both crossings are impossible.
Only the scalar series and differential equation are used;
there is no probability inequality for a current-weighted law.

At the prescribed coupling this gives a signed comparison for the
whole native term:
\[
\boxed{\begin{aligned}
&\frac{\text{original signed pairing with the whole operator (9)}}
       {N^3Z_Nc_2(t)}
-\frac3{8\log N}\\
&\qquad<
\frac{\text{original signed native pairing}}{N^3Z_Nc_2(t)}
<
\frac{\text{original signed pairing with the whole operator (9)}}
       {N^3Z_Nc_2(t)} .
\end{aligned}}
\tag{12}
\]
No absolute value is moved inside any gauge, source or spatial sum.
Both unequal arcs, density factors, coherent orders, the complete
Pfaffian and every electric/magnetic interference term remain.

## 5. What has and has not cancelled

The transported-source contact prevents replacing the two long
orders by the same product: it supplies their exact commutator in
(7). The source Casimir cancels its mixed Haar derivative. Neither
cancellation removes the commutator on the covariant endpoint
difference in (4).

For example, take W_e=I, W_eU_e^{-1}=i sigma_1 and
V_eW_e^{-1}=i sigma_2. The adjacent trace against T_3 is zero,
whereas the outgoing and incoming long traces against T_3 are
1 and -1. Their paired native coefficient in the color-three row is
(lambda_b^3(x)-lambda_b^3(x+e_i))/2.
This coefficient test in the full source algebra detects deleting
the endpoint difference. It neither restricts the physical source
family nor disproves an estimate after the full physical integral.

The next physical estimate is a signed comparison for the whole
numerator involving (9) at the denominator (10). The positivity
of its local temporal-action factors and the finite degree from
[3] do not provide such a comparison for the signed source.
The three pieces in (9) have not been bounded separately.

The full four-dimensional point-split fermion Ward cancellation
in [4] is inherited, not new work here. Invoking it alone returns
the original Ward identity and does not bound (9). Its
curvature-dependent tests cannot be frozen under gauge or
fermionic variations.

Equation (12) is a signed reduction with an explicit small scalar
interval, not a small bound for the whole native relative pairing.
Original numerator signs and an admissible tuned family remain open.
No extra credit, ledger modification, coupling-window inference or
interacting N=36 integral evaluation is claimed.

## Sources at the declared input

Paths below are relative to n1/research/cliff40_20261126/15.

1. b08_connected_ward_20261129/haar/native_ordered_kernel_pairing.md,
   equations (8), (10), (12).
2. b08_native_transport_20261129/physical/native_signed_force_pairing.md,
   equations (5)--(7), section 6.
3. b08_native_transport_20261129/kernel/native_full_source_one_link_reduction.md,
   full-source degree and integration formulas.
4. b08_weighted_current_20261129/ward/complete_defect_cancellation.md,
   complete point-split fermion Ward cancellation.


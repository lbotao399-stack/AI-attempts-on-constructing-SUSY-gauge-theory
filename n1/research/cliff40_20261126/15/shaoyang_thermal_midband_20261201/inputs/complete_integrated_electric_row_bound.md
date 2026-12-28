# Complete integrated electric-row bound

29 November 2026, America/New_York. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.
Input PR #236, f029481e684c69c9d0a0d69da4dccae9fedb08a9,
tree b67e0620e3d8ee4b0f5e31a34314987b7a4732df.

The calculation gives an explicit bound for the negative part of the
original, fully integrated electric derivative row. It uses the complete
magnetic source, its exact four-spinor canonical anticommutation metric,
and the original paired thermal weights. The bound is valid for either
sign of the electric–magnetic cross term. It does not establish the
positive row margin required on the possible numerator-zero set.

The author derived the complete magnetic metric, the finite commutator
sum and the integrated bound. The coordinating author /root independently
checked the paired-weight normalization during the derivation. Distinct
review by a different agent is recorded separately.

## 1. Original full sources and normalization

Throughout,
\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad \beta_N=4\log N.
\tag{1}
\]
The symbols requested in this continuation are exactly
\[
A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t,\qquad
C=-\partial_0^c\operatorname{Re}\langle\chi^E,\chi^B\rangle_t,
\qquad G_+=-\partial_0^cc_2(t)>0.
\tag{2}
\]
Here \(\partial_0^cf(t)=[f(t+1)-f(t-1)]/2\). The brackets are
the original physical coherent-adjoint thermal pairings, with all four
spinor outputs. The actual current remains \(\chi=\chi^E+\chi^B\).

Write the inherited normalized source map as
\[
\widehat{\mathcal O}
=(F_m^{\mathrm{can}})^{-1/2}
 F_m^{\mathrm{can}}[\mathcal O]
 (F_m^{\mathrm{can}})^{-1/2}.
\tag{3}
\]
The full one-slice density, pairing, source ordering and coincident
contacts in [the source theorem](inputs/source_transfer_theorem.md)
are unchanged. In particular the complete magnetic and electric marks
are exactly
\[
\begin{aligned}
T_{\chi^B_a}
&=T\,
 \widehat{\sum_x\chi_a^B(x)}\,T,\\
T_{\chi^E_a}
&=\frac1{\beta_N}T\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
 (F_m^{\mathrm{can}})^{-1/2}
 \{D_i^j,F_m^{\mathrm{can}}[\lambda_b^j(x)]\}
 (F_m^{\mathrm{can}})^{-1/2}T,\\
D_i^j&=L^j_{(x,i)}+R^j_{(x-e_i,i)}.
\end{aligned}
\tag{4}
\]
Both orders of each anticommutator occur. Its complete source and density
derivatives, including the induced cubic coefficients, remain. Formula
(4) is the original [complete temporal-clover identity](inputs/complete_temporal_clover_commutator.md),
not its principal derivative alone.

The positive physical transfer has all its original eigenstates and
\[
Z_N=\operatorname{Tr}_{\mathrm{physical}}T^N>0,\qquad
\sum_a\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2
=N^3Z_Nc_2(t).
\tag{5}
\]
No source-free norm replaces this normalization.

## 2. Exact complete magnetic four-spinor square

The original spatial matrix and the inherited exact normalized
anticommutators are
\[
\begin{gathered}
B_m=(m+4)I-\frac12\sum_{i=1}^3(T_i+T_i^\dagger),\qquad
(1+m)I\preceq B_m\preceq(m+7)I,\\
\{\widehat\psi_r,\widehat{\bar\psi}_s\}
=(B_m^{-1})_{rs}I,\qquad
\{\widehat\psi_r,\widehat\psi_s\}
=\{\widehat{\bar\psi}_r,\widehat{\bar\psi}_s\}=0 .
\end{gathered}
\tag{6}
\]
The source map uses the full annihilation order
\((F_m^{\mathrm{can}})^{-1/2}c(F_m^{\mathrm{can}})^{1/2}\)
and the full creation order
\((F_m^{\mathrm{can}})^{1/2}c^\dagger(F_m^{\mathrm{can}})^{-1/2}\).
The [exact density metric](inputs/exact_full_density_electric_car.md),
equations (5)–(7), proves (6) with the entire pairing matrix retained.
Its cancellation from this anticommutator does not remove it from any
source or thermal factor.

The original magnetic source is
\[
\sum_x\chi_a^B(x)
=\sum_{x,\,1\le i<j\le3,\,c}
(\gamma_i\gamma_j)_{ab}F_{ij}^{\,c}(x)\lambda_b^c(x).
\]
Its real curvature coefficients and its complete coherent adjoint give
\[
\left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
=(-C\gamma_0)_{ab}\widehat{\sum_x\chi_b^B(x)}.
\]
Inside this inherited spinor matrix, \(C\) is the original
charge-conjugation matrix; the scalar \(C\) in (2) is the requested
electric–magnetic derivative cross term.
The matrix \(-C\gamma_0\) is unitary. Thus the sums of the two orders of
the four-spinor square are equal. Their sum is the full coefficient-row
anticommutator.

In the inherited temporal-diagonal coherent frame, every
\(\gamma_i\gamma_j\) preserves the two output blocks. The complete
two-spinor trace contracts the three distinct spatial pairs to
\(2\delta_{(i,j),(k,l)}\). Since \(B_m\) is the identity in these two
spinor entries, (6) gives exactly
\[
\boxed{\begin{aligned}
&\sum_a
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
 \widehat{\sum_x\chi_a^B(x)}
=\sum_a
 \widehat{\sum_x\chi_a^B(x)}
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger\\
&\qquad=
2\sum_{\substack{1\le i<j\le3\\x,y,c,d}}
F_{ij}^{\,c}(x)(B_m^{-1})_{xc,yd}F_{ij}^{\,d}(y)\,I .
\end{aligned}}
\tag{7}
\]
Every spatial and color cross term in the original inverse is present.

The exact four-leaf clover definition is equation (4) of
[the original current theorem](inputs/current_and_ward.md).
For one complete \(SU(2)\) plaquette, write
\(U_p=u_0I+i\sum_cu_c\sigma_c\), with
\(u_0^2+\sum_cu_c^2=1\). This only evaluates its full matrix; no link
or plaquette is removed. With the original generators
\(T_c=-i\sigma_c/2\), the complete curvature has color vector
\[
(F_{ij}^{\,1},F_{ij}^{\,2},F_{ij}^{\,3})
=-\frac12\sum_{p\in\mathrm{clover}_{ij}}
 (u_1(p),u_2(p),u_3(p)).
\]
Consequently \(\sum_c|F_{ij}^{\,c}|^2\le4\). The four plaquettes
may be dependent; the inequality requires no independence. Equations
(6)–(7) prove on the full physical gauge/Fock space
\[
\boxed{
\sum_a
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
 \widehat{\sum_x\chi_a^B(x)}
=
\sum_a
 \widehat{\sum_x\chi_a^B(x)}
 \left(\widehat{\sum_x\chi_a^B(x)}\right)^\dagger
\preceq\frac{24N^3}{1+m}I .
}
\tag{8}
\]
The whole spatial sum precedes the square. All original occupations
and four spinor outputs remain.

## 3. A finite sum for the actual derivative Gram

Let \(\Phi,\Psi\) be real combinations of the original complete
electric and magnetic currents. Their full two-step marks are
\(T_\Phi,T_\Psi\). At the prescribed \(N=3t\), the exact derivative
pairing is
\[
\boxed{\begin{aligned}
&-\partial_0^c\operatorname{Re}\langle\Phi,\Psi\rangle_t\\
={}&\frac1{4N^3Z_N}\sum_{k=0}^{t-1}\operatorname{Re}
 \sum_a\operatorname{Tr}_{\mathrm{physical}}\Big[
 [T,T_{\Phi_a}]^\dagger T^{2t-3-k}
 [T,T_{\Psi_a}]T^{t-3+k}\\
&\hspace{92pt}
+[T,T_{\Phi_a}]^\dagger T^{2t-4-k}
 [T,T_{\Psi_a}]T^{t-2+k}
 \Big].
\end{aligned}}
\tag{9}
\]
All exponents are nonnegative integers; the smallest is \(t-3\ge9\).
For \(\Phi=\Psi\), every displayed trace is a squared
Hilbert–Schmidt norm. For \((\Phi,\Psi)=(\chi^E,\chi)\), the left
side is exactly \(A+C\).

To prove (9), retain every pair of full transfer eigenstates.
For eigenvalues \(r>s>0\), the original two arc weights of the
complete two-step mark give
\[
\begin{aligned}
&-\frac12\Big[
 r^{N-t-3}s^{t-1}+r^{t-1}s^{N-t-3}
 -r^{N-t-1}s^{t-3}-r^{t-3}s^{N-t-1}
 \Big]\\
&\qquad=\frac12(rs)^{t-3}(r^2-s^2)(r^t-s^t).
\end{aligned}
\tag{10}
\]
The ordinary real coherent pairing has the same coefficient under
exchange of the two states. Thus the coefficient in the full ordered
state sum is one quarter, not one half. The finite identity
\[
r^t-s^t=(r-s)\sum_{k=0}^{t-1}r^{t-1-k}s^k
\]
then gives the two terms in (9), since
\(\langle r|[T,T_\Phi]|s\rangle
=(r-s)\langle r|T_\Phi|s\rangle\).

Equal transfer eigenvalues are retained with their zero derivative.
Spatial translation permits nonzero matrix elements only between
equal momenta within each trace; every such common momentum and every
state in it occurs. The independent momenta and histories of products
such as the original \(P\) and determinant are not identified.
All trace identities follow from the existing neighboring thermal
trace bounds and full real polarization. No inverse thermal transfer
is used.

Equation (9) contains the commutator of the complete mark (4).
It is not a rule for replacing it by \([T,D_i^j]\), or for commuting
a source through either intervening thermal arc.

## 4. Actual integrated magnetic derivative bound

For the magnetic source, (4) gives
\[
\langle r|T_{\chi^B_a}|s\rangle
=rs\,\left\langle r\left|
 \widehat{\sum_x\chi_a^B(x)}
 \right|s\right\rangle .
\]
Its complete paired weight in (10) therefore becomes
\[
\frac12(rs)^{t-1}(r^2-s^2)(r^t-s^t)
=\frac12r^N x^{t-1}(1-x^2)(1-x^t),
\qquad x=s/r\in(0,1).
\tag{11}
\]
This \(x\) is only the ratio of the two already retained transfer
eigenvalues. It is not a new source, mass, or integration variable.

For every integer \(t\ge12\),
\[
\frac{d}{dx}\big[x^{t-1}(1-x^2)\big]
=x^{t-2}\big[(t-1)-(t+1)x^2\big].
\]
Hence its exact maximum on \([0,1]\) is
\[
\frac2{t+1}
 \left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
\tag{12}
\]
The remaining factor \(1-x^t\) is strictly below one.

For each complete physical eigenstate \(r\), summing all states below
it and all four outputs is bounded by the full row square in (8):
\[
\sum_{\substack{s:\,\lambda_s<\lambda_r\\a}}
\left|\left\langle r\left|
 \widehat{\sum_x\chi_a^B(x)}
 \right|s\right\rangle\right|^2
\le\frac{24N^3}{1+m}.
\tag{13}
\]
This is a bound on a positive part of the complete state sum.
No physical state is removed from the observable. Combining
(11)–(13) and then summing \(\sum_r r^N=Z_N\) gives
\[
\boxed{
0<-\partial_0^c\langle\chi^B,\chi^B\rangle_t
<
\frac{24}{(1+m)(t+1)}
 \left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
}
\tag{14}
\]
The positive lower strictness is the inherited
[complete electric/magnetic derivative theorem](inputs/original_electric_magnetic_derivative_gram.md).
Its nonzero unequal-energy matrix element also makes the upper
inequality strict. The physical partition and spatial normalization
cancel only in the explicit last step
\[
\frac{1}{2N^3Z_N}\,
\frac2{t+1}
\left(\frac{t-1}{t+1}\right)^{(t-1)/2}
\frac{24N^3}{1+m}\sum_r r^N.
\]
There is no kinematic/physical partition ratio and no different-period
partition. Both thermal arcs, the full density and all state momenta
have been integrated in (14).

## 5. A strict lower bound for the actual electric row

Complete square expansion, retaining both mixed terms, gives
\[
\begin{aligned}
A+C={}&
-\partial_0^c
 \left\langle\chi^E+\frac12\chi^B,
             \chi^E+\frac12\chi^B\right\rangle_t
-\frac14\big[-\partial_0^c
             \langle\chi^B,\chi^B\rangle_t\big]\\
>{}&-\frac14\big[-\partial_0^c
             \langle\chi^B,\chi^B\rangle_t\big].
\end{aligned}
\tag{15}
\]
The first term is strictly positive by the inherited complete real
two-source derivative Gram. The combination in that exact expansion
is not a replacement for the original current or probe.

Thus the original integrated row obeys the explicit strict bound
\[
\boxed{
A+C>
-\frac6{(1+m)(t+1)}
 \left(\frac{t-1}{t+1}\right)^{(t-1)/2}.
}
\tag{16}
\]
No sign assumption on \(C\) was used. In particular, its negative part
is strictly smaller than the positive right-hand magnitude in (16).

Keeping the actual current divisor unchanged gives
\[
\boxed{\begin{aligned}
\frac{A+C}{c_2(t)}
&>
-\frac6{(1+m)(t+1)c_2(t)}
 \left(\frac{t-1}{t+1}\right)^{(t-1)/2}\\
&\ge
-\frac{46656}{2591(N+3)c_2(t)}
 \left(\frac{N-3}{N+3}\right)^{(N-3)/6}.
\end{aligned}}
\tag{17}
\]
The second line uses only the original signed mass cap.
It does not replace \(c_2\) by a bare scale or by an unweighted
Haar second moment.

On the original \(P=0\) set the inherited exact inverse relation is
\[
\frac{\delta}{c_1\partial_0^cc_1-c_2\partial_0^cc_2}
=\frac{A+C}{G_+}
=\frac{(A+C)/c_2}{G_+/c_2}.
\tag{18}
\]
Equation (17) is a negative lower bound; division by the positive
\(G_+/c_2\) cannot turn it into a positive determinant margin.
Neither (14) nor the finite positive commutator Gram (9) gives the
missing signed estimate for the actual electric row. A one-cut
magnetic source norm also does not estimate the electric source's
complete propagated commutators relative to the original current.

The established result is the integrated bound (14) and its strict
row consequence (16)–(17). Actual signed numerator endpoints, positive
electric-row margin on \(P=0\), determinant margin and the original
admissible small-ratio family remain open. The original Pfaffian
polynomials, all electric boundary and Wilson/source/cubic contacts,
both arcs and independent histories, Ward and ledger are unchanged.
Reviewed score: \(1011/25=40.44\). New completion credit: zero.

## Exact checks and provenance

The companion verifier has one primary exact algebra group. It checks
the complete four-spinor magnetic source in the canonical
anticommutation algebra with generic off-diagonal spatial/color
metric entries, the full four-leaf clover square inequality, the
finite two-arc commutator-weight identity at admitted odd and even
periods, the exact maximum in (12), the strict-Gram square expansion
and the signed-mass constants. These checks test the stated universal
algebra; they assign no physical transfer eigenvalues or source
coefficients and evaluate no interacting Haar center.

All six complete input copies are byte matched to their original paths
and Git blobs in the immutable PR #236 tree. The read-only verifier
also checks these bindings. Source checks and distinct review replays
are not additional primary groups.

Signed: ChatGPT, GPT-6 Astra Pro, /root/current_margin_audit.

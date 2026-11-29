# Complete multi-bond and transfer reductions of the linked remainder

29 November 2026, America/New_York. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro. Task cliff40-15, Issue 149,
original Wilson--Majorana B08.3.

Input: PR 214, commit 5be18345136d54ed9076afb64c3822e7cf10fec5,
tree ec43d70fa22ba1d915efc63eeb0789fd67850b37.
The separate PR 213 mass lane at
066aca08ef3b653ea76d64cfd999979e05a1c9ae is not imported or modified.

**The complete linked mark has an exact factorization through two
commutators with the full interacting transfer. A signed bound for its
pairing relative to the actual complete current remains unproved.**
The accompanying multi-bond calculation assembles the matched force
around every spatial plaquette and retains its complete four-gluino
source. An exact original-lattice assignment rules out removing that
actual weighted force as a pure gauge gradient. These are reductions
and a scoped obstruction; no smallness estimate or scored leaf follows.

## 1. The entire linked mark, with the density retained

The inherited notation and canonical source dictionary are unchanged.
In the original potential-centered presentation,

\[
T=(vF_m^{\mathrm{can}})^{1/2}K(vF_m^{\mathrm{can}})^{1/2}.
\]

The fields U,W,V refer to the same preceding, central and following
spatial configurations as in the input. The outgoing bond is e=(x,i)
and the incoming bond is b=(x-e_i,i); a b in a spinor position is the
original contracted spinor index. Every original gauge coordinate,
canonical occupation, spinor output and coherent source order remains.

The complete linked operator in PR 214 orientation equation (9) is
exactly the following single operator:

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)T_{\chi_a^B}\\
&-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
(vF_m^{\mathrm{can}})^{1/2}
\operatorname{tr}_{\mathbf2}\Bigl[T_j\Bigl\{
[U_e,K]vF_m^{\mathrm{can}}[\lambda_b^j(x)][K,U_e^{-1}]\\
&\hspace{52mm}-[U_b^{-1},K]
vF_m^{\mathrm{can}}[\lambda_b^j(x)][K,U_b]
\Bigr\}\Bigr](vF_m^{\mathrm{can}})^{1/2}.
\end{aligned}
\tag{1}
\]

The brackets outside the source map are ordinary operator commutators.
Their products integrate the full central gauge configuration and the
full intermediate canonical density. The proof is the exact kernel
calculation

\[
\begin{aligned}
(U_e-W_e)(V_e^{-1}-W_e^{-1})
 &=U_eV_e^{-1}-U_eW_e^{-1}-W_eV_e^{-1}+I,\\
(U_b^{-1}-W_b^{-1})(V_b-W_b)
 &=U_b^{-1}V_b-U_b^{-1}W_b-W_b^{-1}V_b+I.
\end{aligned}
\tag{2}
\]

The original T_j trace removes the scalar identities; SU(2) inversion
reverses the three outgoing traces. The long and adjacent terms then
give exactly the complete linked temporal mark. Neither opposite
orientation nor the endpoint difference is discarded. Expanding (1)
recovers the original covariant endpoint sum and difference inside the
full source map, with their original central W transport.

In an original annihilator order, the second part of (1) has the exact
full-transfer constituent

\[
\begin{aligned}
-\frac12&(vF_m^{\mathrm{can}})^{1/2}c_b^j(x)
(vF_m^{\mathrm{can}})^{-1/2}\operatorname{tr}_{\mathbf2}\Bigl[
T_j\Bigl\{[U_e,T][T,U_e^{-1}]
-[U_b^{-1},T][T,U_b]\Bigr\}\Bigr].
\end{aligned}
\tag{3}
\]

The creator order has the same bracket followed on the right by
(v F_m^can)^(-1/2) c_b^(j dagger)(x) (v F_m^can)^(1/2).
Both orders are assembled through the original four-spinor dictionary,
with all sums and the magnetic term in (1). Equations (1)--(3) do not
replace the full interacting T squared by the bare K squared.

The uncontracted operator identities

\[
\begin{aligned}
[U_e,T][T,U_e^{-1}]&=(U_eTU_e^{-1}-T)^2\ge0,\\
[U_e^{-1},T][T,U_e]&=
U_e^{-1}[U_e,T][T,U_e^{-1}]U_e
\end{aligned}
\tag{4}
\]

hold on the full kinematic space with the full auxiliary fundamental
index. Positivity in (4) precedes the color trace, odd source, Clifford
contractions and signed pairing. It provides no sign for (1). The
boundary transport in (4) is not substituted for the central transport
in the original source.

The proof also retains both density connections in the exact electric
primitive. The right connection operator minus the left one equals the
half-conjugated derivative of v F_m^can and hence retains the original
spatial gauge force and full Wilson bilinear with the inherited minus
sign. With the two linear source positions this is the joint
four-gluino contribution. No density derivative or Pfaffian-saturating
source coefficient has disappeared in the factorization.

Proof and finite verifier:
[whole linked transfer identity](transfer/whole_linked_two_step_transfer.md).
The source blocking and canonical dictionary used in the proof are
inherited inputs; the new result is the cancellation into the two
complete transfer commutators and its unchanged whole-cut placement.

## 2. What the multi-bond Ward calculation cancels

The actual paired force coefficient has the exact endpoint decomposition

\[
\begin{aligned}
&-\frac14\operatorname{tr}_{\mathbf2}(W_eU_e^{-1}-V_eW_e^{-1})
\left[\lambda_b^k(x)+
(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^k\right]\\
&+\frac12\sum_{j,\ell}\epsilon_{jk\ell}
\operatorname{tr}_{\mathbf2}[T_\ell(W_eU_e^{-1}+V_eW_e^{-1})]
\left[\lambda_b^j(x)-
(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j\right].
\end{aligned}
\tag{5}
\]

The manuscript inserts (5) in the already matched complete force
identity, then groups every spatial plaquette's four edge contributions
before taking any absolute value. Its full two-gluino force coefficient
is -beta I_2(beta)/I_1(beta), with the distinct temporal weight on each
edge still retained. The accompanying joint four-gluino coefficient is
I_2(beta)/I_1(beta). The long-curvature contribution and magnetic
completion stay in that same fully integrated signed identity.

A true covariant gauge-gradient cancels around the full plaquette by
telescoping to a traced commutator. The actual temporal-weighted field
in (5) does not obey that condition. On an explicit assignment of the
original links, valid for every admitted period, its variation of the
complete physical spatial action is

\[
\frac{\beta I_2(\beta)}{3I_1(\beta)}
(\gamma_0\gamma_i)_{ab}
\left[\lambda_b^3(x)+\lambda_b^3(x+e_i)\right]\ne0.
\tag{6}
\]

This is a nonzero polynomial coefficient in the full source algebra.
It excludes exact removal of that field as a pure gauge gradient.
It is not a physical integrated lower bound or a failure of every
possible signed comparison. All remaining gauge integrations and the
other linked terms may still cancel it.

The separate curvature-color and fermion-color contacts cancel only
when both are retained; they are individually nonzero. A proposed
simultaneous gauge change must also retain the adjacent temporal-link
and Majorana-hopping variations. No new graded change-of-variables
theorem is asserted merely from these finite adjoint identities.

Proof and finite verifier:
[complete spatial-slice force](ward/full_slice_plaquette_circulation.md).

## 3. The remaining physical comparison

All new identities retain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta_N=4\log N.
\]

Insert the entire expression (1), with both coherent orders, between
T^((t-2)/2) and T^((N-t-2)/2). Its original real signed pairing is the
half sum of the two conjugate source placements against the complete
opposite current. The denominator is exactly

\[
N^3 Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})T^{(N-t-2)/2}
\right\|_2^2>0.
\tag{7}
\]

The proof needs no cyclic movement of a charged link factor through
the physical trace. All charged intermediates use the full kinematic
transfer before the complete gauge-invariant contraction. Both unequal
arcs, the complete source polynomial, temporal antiperiodicity and all
electric/magnetic interference remain.

The two commutators in (3) still act inside a source insertion. The
inherited positive-cut moment theorem acts on an already formed
complete-current column. Their exact relation has not supplied a
bound for the remaining source-bearing or unmarked thermal column at
(7). Replacing it with an unrelated norm ratio would leave the missing
comparison unproved. The magnetic term must be controlled jointly.

The inherited scalar result remains

\[
0<1-\frac{I_2(4\log N)}{I_1(4\log N)}
<\frac3{8\log N}.
\tag{8}
\]

It bounds the difference between the native and linked signed ratios;
it does not bound either full ratio. The new identities are pointwise
at the prescribed beta, with no coupling-window inference. No uniform
conditional one-bond domination is used.

## 4. Verification, review and unchanged acceptance

Scientific authors: /root/multibond_transfer and /root/multibond_ward.
Integration and operational verifier: /root.
Separate nonauthor internal AI scope reviewer: /root/multibond_acceptance.
This review is not external human refereeing or formal proof certification.

The exact finite checks and their counts are recorded in the component
receipts and the packet verification receipt. They distinguish full
finite algebra fixtures from the original interacting gauge integral.
The runner validates immutable source files and frozen packet files,
captures receipt writes, and replays only the declared new checks.
Replays add no new check groups. Source matching, selected-bond
integration and previously credited normalization are not rerun as new
calculations. No full interacting N=36 integral or proof-kernel check
is asserted.

The original score and target arithmetic are

\[
40.44+0=40.44,\qquad40.46-40.44=\frac1{50}.
\tag{9}
\]

The unchanged open leaves have weights 1/25, 1/25 and 2/25. There is no
additional 1/50 leaf; the already completed supplier cannot be awarded
again. No entire open leaf is discharged. The original controlled-
residual alternative remains available with every original quantifier;
no mandatory endpoint-sign method, uniqueness, gap or stronger residual
rate is added.

The ledger, acceptance criteria, weights, both assessments, every prior
packet and PR 213 remain unchanged. The next estimate is still a signed
bound for the entire operator (1) at the actual denominator (7), after
the remaining integrations, followed by the original complete sign or
admissible-residual argument. No physical numerator sign, admissible
mass sequence or N-scaled physical residual limit is claimed here.

Signed: ChatGPT, GPT-6 Astra Pro, /root.

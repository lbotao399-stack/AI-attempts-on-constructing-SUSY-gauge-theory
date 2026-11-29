# Linked native-current comparison at the prescribed coupling

29 November 2026, America/New_York. Human operator: Li Botao.
AI authors: ChatGPT, GPT-6 Astra Pro, /root/linked_orientation and
/root/linked_comparison; integration: /root.
Separate nonauthor AI reviewer: /root/linked_acceptance.
This is internal AI review, not external human refereeing or formal
proof-kernel verification.

Task cliff40-15, Issue 149, original Wilson--Majorana B08.3.
Input PR 212: aadf154f3f196d5ba04925707a48645b90bbc83a,
tree f6f28c28b150fcd827329b49a84d26d7659775fb.
New branch: work/149-linked-native-20261129, explicitly stacked on
work/149-native-transport-20261129. PR 211's mass-response lane is
neither imported nor modified.

**Result.** Pairing complementary bond orientations before any
estimate gives an exact signed comparison of the whole native term
with one explicitly retained linked mark. Their actual current-relative
pairings differ by exactly minus \(1-I_2(\beta)/I_1(\beta)\).
At \(\beta_N=4\log N\), this difference lies strictly between
\(-3/(8\log N)\) and zero. The remaining linked mark is not controlled
relative to the actual complete current, so the requested native
smallness estimate and scored leaves remain open.

The full force/four-gluino matching and degree-thirteen selected-bond
integration from PR 212 are used as inputs. They are not repeated or
counted as new results.

## 1. Complementary orientations stay together

For each original positive spatial bond \(e=(x,i)\), pair its outgoing
term at \(x\) with its incoming term at \(x+e_i\). Central-link transport
puts their adjacent curvatures in the same frame, but their long
curvatures have opposite orders:

\[
\begin{aligned}
V_eU_e^{-1}&=(V_eW_e^{-1})(W_eU_e^{-1}),\\
W_eU_e^{-1}V_eW_e^{-1}&=(W_eU_e^{-1})(V_eW_e^{-1}).
\end{aligned}
\]

Their symmetric curvature part multiplies
\(\lambda_b^j(x)+(\operatorname{Ad}(W_e)\lambda_b(x+e_i))^j\);
their curvature commutator multiplies the corresponding difference.
Every spinor and color remains in the complete source map.

The transported source has its own Haar derivative. Its commutator
contact converts one long-product order into the other, and the
mixed derivative cancels the adjoint-source Casimir. Freezing this
contact would lose a retained term. The exact complete-source formulas
are equations (4)--(7) of the
[orientation calculation](orientation/complementary_orientation_current_completion.md).

After extracting the electric-current scalar part, add its original
magnetic complement. The single full operator in equation (9) of that
proof contains, together:

- \(+(1-I_2(\beta)/I_1(\beta))T_{\chi_a^B}\);
- the negative temporal-action/adjacent-curvature term multiplying
  the covariant endpoint sum;
- the curvature-commutator term multiplying the covariant endpoint
  difference.

All three stay inside the original full source integration. No
separate absolute bounds are taken. The whole native mark is this
operator minus
\((1-I_2(\beta)/I_1(\beta))T_{\chi_a}\).

## 2. A signed comparison at the actual denominator

The admitted family remains

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad
|m|\le1/2592,\quad\beta\ge4,\qquad\beta_N=4\log N.
\]

The original denominator is exactly

\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2.
\]

Sewing the whole equality with those same powers and the full opposite
current gives

\[
\frac{\text{original signed native pairing}}{N^3Z_Nc_2(t)}
=
\frac{\text{original signed pairing with the whole operator (9)}}
     {N^3Z_Nc_2(t)}
-\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right).
\]

The real pairing is the half sum of the two conjugate source
placements. An unhalved sum would double both sides. No source
placement, arc or electric/magnetic interference is discarded.

The exact scalar differential equation gives

\[
\begin{aligned}
\frac{d}{d\beta}\frac{I_2(\beta)}{I_1(\beta)}
&=1-\frac3\beta\frac{I_2(\beta)}{I_1(\beta)}
-\left(\frac{I_2(\beta)}{I_1(\beta)}\right)^2,\\
0<1-\frac{I_2(\beta)}{I_1(\beta)}
&<\frac3{2\beta}.
\end{aligned}
\]

Hence, at the prescribed physical coupling,

\[
\boxed{
\begin{aligned}
&\frac{\text{original signed pairing with the whole operator (9)}}
       {N^3Z_Nc_2(t)}-\frac3{8\log N}\\
&\quad<
\frac{\text{original signed native pairing}}{N^3Z_Nc_2(t)}
<
\frac{\text{original signed pairing with the whole operator (9)}}
       {N^3Z_Nc_2(t)}.
\end{aligned}}
\]

This compares two complete physical pairings. It does not bound
either pairing close to zero. It uses no coupling average or
positive-probability assumption for the signed functional.

## 3. Why a uniform selected-bond comparison fails

The [complete-source conditional calculation](comparison/full_source_bond_comparison_obstruction.md)
uses the actual original density and an explicit admissible assignment:

\[
U_e=I,\qquad V_e=i\sigma_3,\qquad
\text{four spatial staples}=(-I,-i\sigma_3,I,-I).
\]

The total staple is zero, so the complete six selected Wilson factors
are exactly \(e^{-6\beta}\). The complete density and the original
linear-gluino source factors are even under \(W_e\mapsto-W_e\),
whereas both adjacent electric
coefficients are odd. Both conditional electric-bond integrals vanish.
Both long-curvature traces remain nonzero.

For either canonical spinor position, the full native annihilator
contribution is

\[
\frac{e^{-6\beta}}2
\bigl(c_b^3(x)+c_b^3(x+e_i)\bigr)
\int dW_e\,F_m^{\mathrm{can}}(W).
\]

The creator contribution keeps the opposite original density order.
The inherited complete density lower bound and the canonical
anticommutation relations give

\[
\int dW_e\,F_m^{\mathrm{can}}(W)\ge e^{-24N^3}I,\qquad
\|c_b^3(x)+c_b^3(x+e_i)\|=\sqrt2,
\]

so each displayed native row has norm at least

\[
\frac{e^{-6\beta-24N^3}}{\sqrt2}>0.
\]

Continuity gives open sets of conditioning links where every proposed
finite uniform comparison by that paired electric bond mark fails.
This is an obstruction to that conditional method. It does not
establish failure of a comparison with the full integrated
\(N^3Z_Nc_2(t)\); other bonds, the magnetic current, both arcs and
the remaining signed integrations are still present.

## 4. Verification, review and the unresolved estimate

Each component has its own exact verifier and receipt. The
[distinct acceptance review](reviews/distinct_acceptance_review.md)
checks the written arbitrary-period statements and independently
replays the finite checks. Reviewer replays do not add new groups.
The input registry binds the prior results and protected acceptance
files to PR 212.

| New component | Exact check groups |
|---|---:|
| Complementary orientations, contacts and original-cut signed comparison | 4 |
| Complete-source conditional comparison obstruction | 3 |
| Total | **7** |

The PR 212 matching and degree-thirteen checks are inherited inputs,
not new executions in this count. Finite fixtures check their stated
algebra; the written proofs supply the full admitted-period scope.

Reproduction:

    python3 -I -B n1/research/cliff40_20261126/15/b08_linked_native_20261129/verify_packet.py --replay

The packet verifier compares all frozen inputs and captures receipt
writes without changing repository files. The scoped hosted workflow
uses the exact submitted head.

The remaining calculation is a signed current-relative estimate for
the whole operator (9), retaining its linked temporal-action,
commutator/difference and magnetic contributions. Its local scalar
factors, center parity and finite degree do not supply that estimate.
The existing complete four-dimensional Ward/Fierz cancellation
returns the original Ward identity; it is not counted again.

Neither physical numerator signs nor admissible masses or the
original complete controlled-residual alternative are established.
The full interacting \(N=36\) integral was not executed.

\[
\boxed{40.44+0=40.44,\qquad40.47-40.44=\frac3{100}.}
\]

The original open leaves have weights \(1/25,1/25,2/25\);
there is no additional \(3/100\) leaf to award for this reduction.
A complete \(1/25\) leaf would cross the requested threshold.
No leaf is claimed here, and the ledger, criteria, weights and both
assessment files remain unchanged.

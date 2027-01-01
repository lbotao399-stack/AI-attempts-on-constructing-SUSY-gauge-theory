# Elementary variation with a fixed covariant jet prescription

Use the [physical jet prescription of §13](https://github.com/lbotao399-stack/Quantum-BPS-Ring/blob/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift/research/13-connection-matching.md). Write $D_v=v^i D_i$, $c_v=v^ic_i$. The degree $N$ ghost jet symbol is $D_v^{N-1}c_v$ with the coefficient of $v_1^r v_2^t$ divided by $\binom Nr$. The slot $c_i$ is odd. Let $T_i=(Q_{\rm physical}-Q_L)c_i$ be its even variation. Keep the connection variation separate. Then the elementary response at $(r,t)$ is
\[
  \frac rN D_{(r-1,t)}T_1+\frac tN D_{(r,t-1)}T_2,\qquad N=r+t,
\]
where $D_{(a,b)}$ is the average over all words in the covariant derivatives with those counts. Omit terms of weight zero. This follows by expanding $D_v^{N-1}T_v$ without commuting two covariant derivatives.

For a source polynomial $M$ the resulting response is a linear functional of these symmetrized jets of $T$. A monomial contributes once per odd slot with sign $(-1)^{\#\text{ preceding ghosts}}$. The even variation is put on the left and the other letters are retained in order. This gives the following exact sparse tensors, before any Green function or body-colour evaluation.

| Input | Monomials | Elementary response | Connection on $b$ | Connection on $c$ |
|---|---:|---:|---:|---:|
| $x_2$ | 12 | 42 | 0 | 12 |
| $M_1$ | 597 | 3532 | 480 | 1262 |
| $M_0$ | 973 | 6278 | 0 | 4664 |

The connection columns count nonzero words after collecting the symmetric connection-jet variation. To use the tensors, run

```sh
python3 -B normal.py /path/to/Quantum-BPS-Ring/nonperturbative-lift --export /tmp/normal
```

Use the revision of [detector.md](detector.md). Only the pinned JSON member of the certificate zip is needed. Each output record is a rational coefficient, a tuple of variation name (T1 or T2), colour and two derivative counts, and the remaining word. The $M_1,M_0$ tensors carry external factors $\hbar,\hbar^2$ respectively. Their values leave $T_i$ unevaluated.

## Moving the projected connection into the remaining slots

In the sign convention $D=\partial+[A,-]$ take an odd gauge parameter $\chi$ on the insertion chart. The simultaneous variations $(-D\chi,[\chi,c_i],\operatorname{ad}^*_\chi b)$ give zero on the invariant jets. Here the coadjoint matrix on the dual field is minus the transpose of the adjoint. More explicitly, for a jet of order $N$ the part of $D_v^{N-1}[\chi,c_v]$ with $k$ derivatives on $\chi$ has binomial coefficient $\binom{N-1}{k}$. After polarization the factor at $(a,b)$, $a+b=k$, is
\[
 \frac{r}{N}\binom{r-1}a\binom tb+
 \frac{t}{N}\binom ra\binom{t-1}b
 =\frac{N-k}{N}\binom ra\binom tb .
\]
For $k>0$ this is exactly the opposite of the connection variation induced by $-D\chi$. For the dual jets the corresponding factor is $\binom ra\binom tb$. At $k=0$ the terms sum to the global colour action, zero by invariance. The odd Leibniz sign cancels the sign for moving the odd parameter through preceding ghosts. The program checks the entire identity in each of the three polynomials, including the global term.

In §12 the projected orientation direction is $u_i=DH_i$. At fixed collective coordinates the parameter $\chi=P_L\eta^{\dot1}(H_1-iH_2)$ supplies the subtracted term in §13, suppressing the background factor. If $R=R^0-D\chi$ and $T_b$ denotes the elementary dual variation, the insertion response obeys the exact replacement
\[
 \delta_{R,T,T_b} M
  =\delta_{R^0,\ T-[\chi,c],\ T_b-\operatorname{ad}^*_\chi b} M.  \tag{1}
\]
This is a local identity on the specified fields. It requires no gauge change of the integration cycle. In particular the sign of a transferred term in the remaining variation is fixed. It is invalid to delete the connection projection while leaving the remaining slots unchanged.

For a check of size and sign, integrate the term proportional to $P_L$ in the angular formula of §13 with the position measure $\pi^2 s\,ds$. In units $\pi^2 P_L/\rho^4$ its coefficient is
\[
 \frac{16}{9}\{51B(6,6)-463B(5,7)\}=-\frac{3364}{10395}.
\]
Using the displayed large-$L$ projection coefficient $1/16$ gives $-841/41580$ in the logarithmic term. The constant from that projection and the other radial bulk piece is
\[
 (-7/48)(-3364/10395)-724901/27941760=197929/9313920.
\]
These reproduce the cited connection constants. Equation (1) shows where the same projected contribution appears in an elementary-slot calculation. Nothing here proves cancellation of the physical logarithm after all terms are included.

## What still enters the computation

The pure-ghost response at order $b_H^2$ needs both the genuine second variation of its jets and pairs of first variations. The tensors above are the coefficients of the elementary odd variation, before inserting the background expansion. The physical $T$, its dependence on the external sources, the remaining action, measure and BV variations, finite faces and the coincident prescription are needed for a number in the microscopic convention. In particular a gauge component fixed by (1) cannot determine the normal component.


### Second response of the pure-ghost polynomial

The same command exports `M0_second.json`. For each **full covariant jet** use $c_j(b_H)=c_j^{[0]}+b_H c_j^{[1]}+b_H^2 c_j^{[2]}+\cdots$, where the square bracket denotes a Taylor coefficient, including the factorial. For each five-letter word the coefficient at second order has five terms with one order-two tag and ten terms with two distinct order-one tags. Canonicalization by the tuple (order, colour, first degree, second degree) includes the odd permutation sign. All $4865+9730=14595$ coefficients remain. Erasing tags reconstructs the original exterior word up to order, so terms from different source words cannot cancel. The program checks the result against a second expansion using independent rational rescaling functions for the two orders, on every original word.

This tensor is the polynomial acting on the background jets. It includes the connection changes only through the supplied full jets. For the second derivative of the insertion alone multiply by two. For the coefficient of a weighted insertion the additional terms are the first coefficient of the weight times the first coefficient of the insertion and the second coefficient of the weight times the unvaried insertion. Evaluation of the order-two jets and of those weight coefficients is pending.

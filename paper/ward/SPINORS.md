# From the lattice contact to the Minkowski tensor

Run `python3 -I -B paper/ward/check_spinors.py` from the repository root.
The optional argument points to another checkout of the paper branch.
The reference revision is `7e958aa62187c293baa94044c5a5abf1d67488c0`.
The script reads the literal matrices in `Paper.Step01`, `Paper.Step02` and
`Paper.Symmetry`. It checks source excerpts of `Paper.Target` and `Paper.Step24`
against pinned digests. The calculation below is an independent transcription
in Gaussian integers. The text checks catch source drift and do not interpret Lean.

## Wick signs

Use time index 3. Write $E$ and $M$ for the Euclidean and Minkowski conventions.
For each index, `diracGamma` and `timeFactor` give

| index | multiplier on $\gamma^M$ to obtain $\gamma^E$ | multiplier on that index of $F^M$ to obtain $F^E$ | product |
|---|---|---|---|
| $0,1,2$ | $-i$ | $1$ | $-i$ |
| $3$ | $1$ | $-i$ | $-i$ |

Each contraction of the two strength indices therefore contributes $(-i)^2=-1$.
The upper two rows of $\gamma_M^\rho\gamma_M^\sigma$ select the plus chirality.
For $P_\pm=(1\pm\gamma_5)/2$, the contact coefficients on those rows obey

$$
-\beta F^E_{\rho\sigma}\gamma^E_\rho\gamma^E_\sigma P_\pm
=\begin{cases}
+\beta F^M_{\rho\sigma}\gamma_M^\rho\gamma_M^\sigma & (+),\\
0 & (-).
\end{cases}
$$

The script compares both orders of each antisymmetric index pair together,
with the common $\beta$ removed and both sides doubled. For either gamma
ordering in `QuantumTheory.supercurrent`, the spatial components acquire $i$
and the time component acquires $-1$. With $t=-i\tau$ the time derivative
contributes $-i$. Thus every term of the formally continued divergence acquires
$i$. The second ordering is a test of the target's allowed mixing. Only the
first ordering occurs in `Step24.current`.

## Lorentz and adjoint conventions

The script differentiates the target formulas at the identity along
$X=\sigma_j,i\sigma_j$ for $j=0,1,2$. These span $\mathfrak{sl}(2,\mathbb C)$
over the reals. For $L$ the derivative of `lorentz` and
$D=\operatorname{diag}(X,-X^\dagger)$ the derivative of `spinor`,
the coefficient of $P_a$ in the transformed charge algebra requires

$$
-X\sigma^a-\sigma^aX^\dagger=\sum_b L^a{}_b\sigma^b.
$$

For each $r<s$ the script checks the two contracted gamma matrices and
both orderings of the three gamma matrices. Writing $H^m_{rs}$ for either
three-matrix coefficient antisymmetrized in $r,s$, the check is

$$
\sum_k(L^r{}_k H^m_{ks}+L^s{}_k H^m_{rk})-H^m_{rs}D
=-DH^m_{rs}-\sum_k L^m{}_k H^k_{rs}.
$$

For the contact, omit the free vector index and the last sum.
The Majorana adjoint $B=-(C\gamma_3)^T$ satisfies
$\bar B B=1$, $\bar D B=BD$, and $B^T(CP_\pm)^\dagger B=CP_\mp$.
The last equality includes reversed field order. Two negative controls exchange
the chiral projectors and reverse all three Pauli signs independently.

These checks concern tensor coefficients. They leave open the normalization
of the renormalized charge, analytic continuation of the correlators, and
the vanishing of the breaking insertion in Step 25.

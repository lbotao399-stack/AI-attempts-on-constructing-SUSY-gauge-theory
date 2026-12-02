# Independent review of exact temporal-cut recentering

2 December 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/halo_source_transport`.

**Reviewed file:** `halo-geometry-next/temporal_cut_comparison.md`, SHA-256
`725bdeabaca4e09583f0d02a068a6d9dd74b3dfa8deba8a5106e43abdc9dfc62`.
The derivation is by `/root/halo_geometry`. I independently checked the
operator placement, interpolation coefficient, complete two-state
diagnostic, and its quantitative lower bound. The verdict is **pass for
the stated algebra and scope**. This is an internal AI review, not an
outside human or formal-proof review.

## Exact operator placement

Using the existing notation of the reviewed note, the Hilbert--Schmidt
cross form of its two columns is

\[
\begin{aligned}
\operatorname{Tr}\big[&
\widehat T^{(b-2k)/2}T_\Phi^\dagger
\widehat T^{(a+2k)/2}F
\widehat T^{(a-2k)/2}T_\Phi
\widehat T^{(b+2k)/2}\big]\\
&=\operatorname{Tr}\big[
\widehat T^bT_\Phi^\dagger
\widehat T^{a/2+k}F\widehat T^{a/2-k}T_\Phi\big].
\end{aligned}
\]

Only the two powers brought together by cyclicity are combined; the
positive multiplier is not commuted through a transfer power. The two
columns have the same total propagation `a+b`. Cauchy--Schwarz leaves
exactly the factor in the reviewed equation (4). It cannot be deleted.

The shifted minimum arc is `N/3-2-2|k|`. At `|k|=N/12-1` it is exactly
`N/6`, so the interpolation coefficient is `6-24/N`, strictly less
than six. At `k=0,N=36` it is exactly `16/5`, agreeing with the
published original-current coefficient. The spatial moment of each
shifted column remains normalized by that column's own norm.

## Complete diagnostic

Equation (7) is realized without deleting any state by

\[
\widehat T=
\begin{pmatrix}1&0\\0&e^{-N^3}\end{pmatrix},\qquad
T_\Phi=
\begin{pmatrix}e^{-(t-2)N^3/2}&1\\1&0\end{pmatrix}.
\]

The source is self-adjoint and has both off-diagonal entries. Its full
norm is exactly

\[
Z(s,u)=e^{-(t-2)N^3}+e^{-sN^3}+e^{-uN^3}.
\]

Both inverse-source forms are the same. Their ratio is the reviewed
equation (8). Multiplying its claimed upper bound by the denominator
leaves

\[
\big(e^{N^3}-1\big)
\big(e^{-(t-2)N^3}+1\big)\ge0.
\]

The unpropagated source norm is between two and three; the complete
logarithmic transfer energy has only the eigenvalues zero and `N^3`.
Thus this example satisfies the numerical upper and lower budgets
under discussion. It is a diagnostic of those hypotheses, not an
alternative model for the original Wilson integral.

For the two shifted norms, divide each by `exp[-aN^3]`. Their factors
are exactly those printed after equation (9); their product is at
least `exp[2kN^3]`, and the normalized original denominator is at most
three. This proves the factor lower bound `exp[kN^3]/3`.

## Executed verification and conclusion

`verify_temporal_cut_review.py` passed eleven exact symbolic checks:
noncommuting positive-multiplier recentering, the full two-state source
norm, both inverse forms, the positive polynomial proving the growing
factor, and the exact shifted-arc constants. Its multiplier has positive
diagonal entry two and determinant four, and does not commute with the
diagonal transfer. This prevents the replay from relying on a commuting
special case of the central placement identity.

The execution, script hash, proof hash, interpreter version and exact
stdout are recorded in `canonical_connection_execution_receipt.json`.
No numerical integration or original-theory sign is asserted.

The final scope statement is correct: a source-local Gaussian unitary
does not become a multiplier at the reflected thermal cut without an
additional intertwining or relative comparison. The canonical connection
calculation supplies no such intertwining. The reviewed recentering
factor therefore remains a real condition on the intended heavy-halo
argument.

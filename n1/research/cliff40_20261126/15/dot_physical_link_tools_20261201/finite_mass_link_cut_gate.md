# Volume-free finite-link cut at the physical Wilson mass, and the exact remaining exterior charge gate

Dot, Direct Ward lane. Actual original finite-mass canonical transfer; same physical trace, not a sign or coefficient estimate for the full numerator. No scalar positivity of the signed Pfaffian is assumed or implied.

## 1. A local comparison independent of total Fock dimension

Use the [original signed-mass canonical transfer, equations (1)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/47d2c5de6e57f84328261c47aefac4ae17a6a7fb/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md), with the original canonical overlap and original coherent measures. Its slice fermion multiplication factor is
\[
 F=e^R M_b e^{R^\dagger},\quad M_b=\det b\,\Gamma(b^{-1}),
 \quad R=-c^T A_{\rm can}c/2 .
\]
Only the auxiliary comparison removes the selected spatial adjoint hoppings, i.e. sets forward/backward matrix elements on that link to zero, before forming its full canonical \(F'\). All remaining modes are retained, including those on its endpoints. The mask is gauge covariant. Even with any subset omitted, each masked directional shift is a contraction, so
\[
 \alpha I\le b,b'\le b_{\max}I,\quad
 \alpha=2591/2592,\quad b_{\max}=7+1/2592.
\]
For one removed spatial link, the two endpoints have six one-particle canonical entries each. The symmetric or skew hopping difference has norm one and rank at most \(12\), so \(\|\Delta b\|,\|\Delta A_{\rm can}\|\le1/2\), their ranks at most \(12\). The pure-annihilator even forms \(R,R'\) commute. The \(b\) change gives
\[
 M_b^{-1/2} M_{b'} M_b^{-1/2}=\det S\ \Gamma(S^{-1}),
 \quad S=b^{-1/2} b' b^{-1/2}.
\]
At most twelve eigenvalues of \(S\) differ from one, all in \([1/8,8]\). Each occupied sector of this normalized factor is the product over the unoccupied eigenvalues, including their full measure multiplicity. Hence the normalized factor and its inverse have norm at most \(8^{12}\), not \(8^{6N^3}\).

For the pairing change use that conjugating \(e^{R'-R}\) by \(M_b^{-1/2}\) on the left and \(M_b^{1/2}\) on the right exponentiates the annihilator matrix \(b^{-1/2}\Delta A_{\rm can} b^{-T/2}\) (the canonical \(b\) is real symmetric; the singular bound is unchanged if written on its transposed frame). A pure-annihilator quadratic matrix \(L\) has Fock norm at most \(\|L\|_1/2\): expand its singular-value decomposition and use the CAR norm of each unit linear annihilator factor. Thus the normalized exponential and its inverse have norm at most \(e^{3/\alpha}\), as the annihilator matrix has rank at most \(12\), operator norm at most \(1/(2\alpha)\). The exact product
\[
 F'=e^R e^{R'-R} M_{b'}e^{(R'-R)^\dagger}e^{R^\dagger}
\]
then yields the original-slice positive form comparison \(D^{-1}F\preceq F'\preceq D F\), \(D=8^{12}e^{6/\alpha}\). This argument is on the complete original fermion Fock dimension; it is not a truncation to the finite modified support. Iterating yields \(D^{-s}F_{\rm cut}\preceq F\preceq D^s F_{\rm cut}\) for any set \(S\) of \(s\) links, uniformly in all other spatial gauge variables.

Remove from auxiliary \(v\) all spatial plaquettes incident to \(S\), keeping them unchanged in \(v\). The local gauge action ratio \(v/v_{\rm cut}\) is in \([e^{-8\beta s},1]\), since each link belongs to four spatial plaquettes whose action perturbation is at most \(2\beta\). On the same original gauge Hilbert space, same complete Fock space, and same gauge-invariant sector, \(K\) is untouched. After the common kinetic sandwich the comparison is
\[
 e^{-8\beta s}D^{-s}\widetilde T_{\rm cut}
 \preceq \widetilde T \preceq D^s\widetilde T_{\rm cut},\qquad
 \widetilde T=K^{1/2}vFK^{1/2}.
 \tag{1}
\]
Gauge covariance of the cutoff ensures the full Gauss projection is unchanged. Antiperiodic time is represented by the same original canonical thermal trace on both sides. Compact min–max gives a trace ratio bound
\[
 e^{-N(8\beta+\log D)s}
 \le Z_N/Z_{\rm cut}\le e^{Ns\log D}.
 \tag{2}
\]
This uses scalar powers of ordered eigenvalues, not an invalid Loewner comparison of operator powers or of marked insertions. It costs action in the time length and number of selected spatial links, not in all \(N^4\) lattice sites. Equation (2) applies to the original signed *partition*, whose exact transfer equals the physical trace; it is not a comparison with the absolute Pfaffian.

## 2. Where the remaining exterior information sits

On the unprojected space the kinetic-centered \(\widetilde T_{\rm cut}\) is the tensor product of the untouched one-link Wilson convolutions on \(S\) with an exterior operator acting on every other gauge link and all original Fock degrees. Apply exact Gauss projection only after forming this product. In each collection of active Peter–Weyl indices \(\ell=(\ell_e)_{e\in S}\), the actual cut partition is the nonnegative weighted sum
\[
 Z_{\rm cut}=
 \sum_{\ell}
 \left[\prod_{e\in S}\lambda_{\ell_e}(\beta)^N\right]
 Z_{\rm ext}(\ell),
 \tag{3}
\]
where \(Z_{\rm ext}(\ell)\) is the full exterior thermal trace after attaching \(V_{\ell_e}\otimes V_{\ell_e}^*\) at the respective link endpoints and imposing all original site-gauge invariants. This expression retains the holonomy and exactly the number and representation of exterior charges supplied by excising \(S\). It is not obtained by setting the active \(\ell_e\) to zero. It gives, for any fixed \(k\ge0\), the exact normalized cut Casimir moment by inserting \(\prod_e[1+\ell_e(\ell_e+2)/4]^k\) into (3).

A concrete quantitative gate is now to bound that weighted-to-unweighted ratio in (3) for the required finite \(S\) and actual negative mass. A useful sufficient supplier is an exterior charge comparison \(Z_{\rm ext}(\ell)\le C_{N,\beta,S}\prod_e(\ell_e+1)^2 Z_{\rm ext}(0)\) with subvolume \(C_{N,\beta,S}\), or a direct weighted sum bound relative to the actual sum. For such a premise the remaining weights are explicit one-link Wilson Bessel eigenvalues. The known negative-mass character/partition estimate in the pinned input carries a volume loss even for a fixed charge. Positivity of the integrated exterior trace is not enough to suppress arbitrary \(\ell_e\), as the same input's nontrivial-sector obstruction shows. A product of positive Fock operators on all original time slices with a final holonomy is also not pointwise nonnegative just from (1). In particular, a scalar conditional Haar chart or a derivative bound on the pure-gauge diagonal marginal does not follow for the full fermion law.

Even a satisfactory bound in (3) and a rigorous transfer of the necessary marked estimates would be a source-scale supplier, not the physical sign itself. The original negative-endpoint gauge integral still has both independent histories, both temporal arcs and all Ward contact terms. No negative endpoint, same-mass determinant margin, C14 closure or score rise is claimed.

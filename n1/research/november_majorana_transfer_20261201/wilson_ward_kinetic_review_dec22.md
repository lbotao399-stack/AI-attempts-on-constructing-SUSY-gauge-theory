# Independent technical review: Wilson kinetic insertion and selection

Scope: independent Codex review of the algebra, signs, finite checks, and selection argument in the two Wilson Ward notes. This review does not certify the full B08.3.5 residual or B08.4 trajectory, and does not promote their scope.

Pinned proof inputs: `73ac6ff44d2663368af0c00e00122587ca3fa98b` (`wilson_ward_axial_projection_dec22.md` and its checker) and `4d9254559b1d8c950099dd0901e0e5701b7dc9fe` (`wilson_ward_kinetic_selection_dec22.md` and its checker). Both pinned files match the working copies. Physical conventions and dependencies are retained as cited in those notes, including the original signed adjoint Majorana integral, temporal antiperiodicity, independent full integrations, complete clover placements, and the fixed Wilson coupling sequence.

## Findings

The finite algebra is internally consistent. In particular, with $H_0=\gamma_5D_W(0)$, $H_0^2=D_W(0)^\dagger D_W(0)$, and the stated shift conventions, the commutator in (5) has the displayed sign. Summing (6) gives $R-H_0^2/2$; the onsite value (9) is $-6$; the $u^2$ coefficient in (5) of the selection note is therefore $-(6+o(1))/r^4$. The affine/quadratic mass decomposition (4) follows from $H_m^2=H_0^2+2mR+m^2$ and the stated equation-insertion removal, with no projection of a fermion row. The identities apply at singular fixed-link matrices because they are finite Berezin identities.

I checked the two insertion signs in (3) directly. For $\delta_5\lambda=\mathrm i\gamma_5\lambda$, each even-Clifford external operator commutes with $\gamma_5$; varying the two external fields gives $2\mathrm i\operatorname{tr}(C\Phi_t\chi(0)^T)$. The exponent variation is the negative of the action variation, $-\mathrm i\lambda^TJ(m+R)\lambda$, and the Jacobian has zero first variation. The change-of-variables identity therefore gives $A_t^\Phi(m+R)=\ell_1(\mathcal G^\Phi)$ with the positive sign and the displayed factor $1/2$. For $\delta\lambda=H_m\lambda$, $H_m^TJ=JH_m$ makes the two terms in the bilinear variation equal, so $\delta(\lambda^TJH_m\lambda/2)=\lambda^TJH_m^2\lambda$; $\operatorname{tr}H_m=0$ removes the Jacobian. The external variations are equation rows, whose contacts with the remaining ordinary field vanish at the separated probe/sink supports by the cited undivided equation identity. Thus the change-of-variables identity yields $A_t^\Phi(H_m^2)=0$ with the stated positive insertion convention.

The single-$u$ avoidance budget is consistent: the leading quadratic coefficient is eventually at least $N^{-1}$ for $r^4\le N^{1/2}$; the sublevel length bound is $216N^{-51/8}$, hence summable; the derivative estimate from polynomial Markov is $O(V^3)$ under the cited pressure bound. The $N^{-40}$ root separation then yields the stated $N^{-22}$ exclusion implication. The small root disks use at most $54V$ factors and have relative variation bounded by $\exp(108VN^{-6})-1<1/2$. The endpoint sign argument needs the added $r_N\le(\log N)^2$ cap, which is present. The rational-mass selection preserves regularity and makes the full first contribution, including its prefactor, smaller than $N^{-1}$.

For the uniformity passage in §2 of the selection note, fixing $r$ first leaves a finite-degree polynomial family in the compact parameter $u$. The fixed-patch convergence is coefficientwise, hence uniform in $u$; the same applies to the finitely many permitted integer placements and to compact unit source lists under the cited measured-patch theorem. The limiting $B^\dagger B$ reading is controlled by the full twelve-component $L^2$ estimate (2), giving the stated $C/r$ after centering; the linear root insertion uses Gaussian Cauchy–Schwarz and the bounded free coincident contraction, giving $C/\sqrt r$; the pseudoscalar has zero free coincident spin trace. These are estimates of limiting coefficients after the finite signed expectations have converged; no positivity or Cauchy–Schwarz inequality is applied to a finite signed history. The diagonal largest-passing-range selection is compatible with the uniform mass and $u$ tests and the signal threshold slack. I find this transfer internally consistent conditional on the cited measured-patch and threshold results.

The remaining limitation is correctly stated: the local $X_{r,u}$ bounds and the logarithmic control of the denominator do not estimate the complete signed sum $\mathfrak L_t(X_{r,u}+V_{r,u})$ relative to $|\delta|/N$. Thus the displayed reduction is not a proof that the physical Ward quotient vanishes.

## Checks run

Working tree, using the requested isolated interpreter:

```text
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_ward_axial_projection_dec22.py
PASS 4922 exact assertions, 345 nonzero singular rows, 60 nondegenerate products
/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_ward_kinetic_selection_dec22.py
PASS 4192 modular matrix or exact arithmetic assertions
```

Both pinned checker versions were also executed from `git show` through the same interpreter and returned the same outputs. The checks support only their finite matrix and exact arithmetic assertions, not the uniform compact-limit, pressure, or large-volume estimates.

Reviewed and signed, OpenAI Codex GPT-6 Luna /root/kinetic_verify_dec22, under Li Botao, 22 December 2026 UTC.

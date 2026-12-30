# What the column average would buy

## 1. Physical units and exceptional index

Use the same $\nu$, ordered matrix and unmodified probability as [the index comparison](../mass_gap_u04_chiral_defect_20261230/physical.md). The new [physical application](WardDeflatedPhysical.lean) gives for $b>0$, $0<m\le1$ and $m/b\le1/4$,

$$
 \mathbb E_m\nu^2\le16(m/b)^2\mathcal C +4\pi_m(|\nu|=2).
$$

Under $4\mid\nu$ on every nonzero-gauge-density configuration,

$$
 \frac{a^2}{2m^2}\mathbb E_m\nu^2
 \le 8(a/b)^2\mathcal C. \tag{1}
$$

Only evenness is needed for the version with the exception. The [untwisted index argument](../overlap_adjoint_20261205/nonabelian_center_index.md) has its own analytic inputs. No topological classification is formalized here. At $m=a\rho$ and $b=c a/\beta_N$, $c>0$, (1) is at most $8\beta_N^2\mathcal C/c^2$ once $\rho\beta_N\le c/4$. This addresses precisely the global term of [source 39, U13 (9)](../post100_actual_physical_source39_20261230/U13/U13-actual-smooth-spatial-axial-connected-quadratic-shell-pressure-source-dec30.md) subject to that estimate's other hypotheses.

For $0<h\le b/4$, let $N_h$ count all complex slots with $\sigma_i(A)\le h$. Then

$$
 \mathbb E_m\left[N_h^2\mathbf 1_{\{N_h\ge4\}}\right]\le16(h/b)^2\mathcal C.
$$

This comparison includes balanced low modes. Unlike the index estimate it requires no mod-four assumption. The count is massive and includes equality. The comparison does not infer a probability bound for an arbitrary one- or two-slot event below four.

By [the two-sided bounds](README.md), boundedness of $\mathcal C$ on **any** positive-mass family is equivalent to boundedness of the degree-16 ratio there. The [growing-band obstruction, §4](../mass_gap_u04_spectral_pressure_obstruction_20261230/pressure.md) rules this out, under its selected analytic inputs, whenever $b\ge(a/x_N)x_N^\lambda$ for fixed $\lambda>0$. At $\beta_N\asymp x_N$ a fixed $c a/\beta_N$ does not have such a margin. The estimate at this radius is open. The conditional single-run guarantee provides no cutoff-uniform tail control on the original gauge probability.

## 2. Why retain all residuals

Since each residual is at most the initial trace plus one, $(1+\|B\|_F^2)^2$ is a sufficient majorant for $\Delta$. Its integral can be much larger. Consider two finite matrices with four slots each and equal *prior* weights. At the first all four singular values are one. At the second all are $m$. Two standard skew blocks scaled by one or by $m$ realize these values. Their positive sea weights are $1$ and $m^2$. For $0<b\le1$,

$$
 \mathcal R=\frac{\sqrt{1+b^4}+\sqrt{m^4+b^4}}{1+m^2}
 \le 2\sqrt2,
$$

whereas

$$
 \mathbb E_m(1+\|B\|_F^2)^2
 \ge\frac{m^2}{1+m^2}(1+4(b/m)^4)^2\ \longrightarrow\ \infty
$$

at fixed positive $b$ as $m\downarrow0$. The example is a finite matrix law. It makes no frequency claim about the gauge measure. At four slots the truncation also equals the full symmetric sum. Thus even that full price would not justify moving the root outside an average of a high inverse moment.

An analogous loss is possible if one keeps a fixed number of directions in place of adaptive residuals. Choose a rank-one self-adjoint $B$ with range orthogonal to all those directions. A proposed deterministic projection away from their span leaves the large singular value intact at every step. If strictly positive definite matrices are required, add $\epsilon I$ and let $\epsilon\downarrow0$ at fixed dimension. This limiting illustration concerns fixed projections. The theorem uses the probabilities of the evolving residual itself.

## 3. Computation using positive solves

This is an implementation identity in exact arithmetic. The theorem uses all physical column weights. Let $U$ contain the orthonormal directions already accepted. Inductively $M=(I-UU^\dagger)B$ because the next direction is orthogonal to all columns of $U$. Initially store

$$
 w_i=(B^\dagger B)_{ii}=\|B e_i\|^2,\qquad a=1+\sum_i w_i.
$$

For a selected positive-weight column, solve for $B e_i$, project off $U$ and normalize to get $u$. Compute $v=B^\dagger u=Bu$ by a second solve. Then append $u$ to $U$ and update

$$
 w_i\gets w_i-|v_i|^2,\qquad a\gets a-\|v\|^2.
$$

Indeed the squared length removed in column $i$ is $|u^\dagger M e_i|^2=|u^\dagger B e_i|^2$. There is no change on a skip. At most two further applications of $b^2(A^\dagger A)^{-1}$ are required per non-skip step. One can store at most 16 directions and an array of weights, apart from the solver workspace. **Initialization still costs up to one solve per physical slot** if the diagonal is unavailable. There is no assumption that this diagonal can be computed free of cost. The last update can be omitted for an isolated record.

[The numerical test](check_original.py) compares the implicit recurrence against dense orthogonal updates, including zero $b$, near resonances and massless backgrounds with eight exact zero slots before adding the positive mass. Reorthogonalization and a guard on roundoff in tiny weights are numerical choices. This test supplies no probability guarantee for inexact linear solves.

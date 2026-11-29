# Independent review of the mixed-probe determinant floor

For $3\mid N$, $N\ge9$, $|m|\le1/2592$, and every probe $(1-u)\chi^E+u\chi^B$ with $0\le u\le1$, the ordered compact determinant is at least $3/8$ times the positive axial expression in (26) of the [reference determinant](../../b08_physical/determinant/all_period_reference_determinant.md). I checked the [proof](mixed_probe_determinant.md) at SHA-256 `a8eab3bf15ae64c3fbe84d96ff5b708424d70f7ca05633ae7fd79ae3d35fa0d8` and ran its [symbolic checker](check_mixed_probe_determinant.py) at `cc4c25c958929d4b7dff1d981663292dc85438e0c1c073638b7c97120d488e3a`.

Expanding $c_1\tau_2-c_2\tau_1$ from the [primitive rows](split_probe_roots.md) gives (2), including the positive sign on the signed scalar product. For magnetic mode $i$ and electric mode $j$, the only possible loss after discarding positive terms is $-|a_i a_j|z_iDz_j$. If $a_i<0$, the Wilson identity gives $|b_i-\cosh\omega_{f,i}|\le\sinh F_0$ with $F_0=|\log(1+m)|\le\omega_{f,i},\omega_{f,j}$. Monotonic decrease of $\tanh(hv)/\sinh v$ for $h=N/6$ then gives $|a_i|z_iDz_j\le x_i\tanh(h\omega_{f,j})Dz_j\le x_iDx_j$. If $a_i>0>a_j$, the first term of $Dx_j$ pays for the first term of $|a_i a_j|(z_i/x_i)Dz_j$. The second loss is covered by $r_i x_jDy_i$ because

$$
(b_i-\cosh\omega_{f,i})|b_j-\cosh\omega_{f,j}|\cosh\omega_{b,j}
< 2w_i^2\frac{7}{2000}
<\sinh^2\omega_{b,i}\cosh\omega_{f,i}.
$$

The first case includes the negative magnetic harmonic mode, and the second includes the negative electric harmonic mode. Equal-sign pairs have nonnegative contributions directly.

The pure electric determinant supplies the entire axial term (26). For the pure magnetic determinant, the $\cosh\omega_b\sinh\omega_f$ term of $Dy$ alone gives a ratio to (26) at least $(B/E)^2\cosh\omega_b/\cosh\omega_f$. At $(2\pi/N,0,0)$ this exceeds $(7/9)^2(1000/1001)>3/5$. Since the mixed coefficient is nonnegative, the ratio for any probe is bounded below by

$$
(1-u)^2+\frac35u^2=\frac38+\frac85\left(u-\frac58\right)^2.
$$

As a separate check, I used the primitive rows at $t-1,t,t+1$ in 160-bit Arb arithmetic at $N=9,48$, $m=-1/2592,0,1/2592$, and $u=0,5/8,1$. All eighteen determinants exceeded the stated axial floor. Uniform fixed-period convergence on the compact mass and probe rectangle transfers positivity to the original determinant divided by $g^4$ for $0<g<g_*(N)$. A lower bound for $g_*(N)$ relative to $K_0^{1/2}/\sqrt{\log N}$ remains open. [Fixed-period compact convergence](../../b08_physical/determinant/sources/compact_ward_root.md)

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 29, 2026.

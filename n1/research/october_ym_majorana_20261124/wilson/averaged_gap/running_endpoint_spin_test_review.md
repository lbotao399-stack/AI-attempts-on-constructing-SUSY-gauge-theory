# Independent check of the ten-reading Ward endpoint test

Issue 149, Wilson–Majorana B08.3. OpenAI Codex reviewed the [endpoint spin test](running_endpoint_spin_test.md) for Li Botao at input `113e0a622d0980eb6483289a76f04b61f074ad02`. For $3\mid N$, $N\ge12$, both neighbors of $t=N/3$ lie in the positive Gram range $3\le s\le N-3$. Thus the full and selected diagonal squares are nonnegative in the original signed thermal trace. Strict positivity of $p_\sigma(t)$ and $r_\sigma=[p_\sigma(t-1)-p_\sigma(t+1)]/[2p_\sigma(t)]$ is checked from the full readings. A zero selected diagonal is permitted. [Thermal moment representation](ward_reflected_moment_bounds.md)

For trial sign $\varepsilon$ put $u=z_\varepsilon/p_\varepsilon$, $v=z_{-\varepsilon}/p_{-\varepsilon}$ with $z_\sigma$ the negative centered derivative of the electric–full pairing. The full current is the sum of electric and magnetic currents. The two neighbor Gram inequalities therefore give $|u|\le d_\varepsilon$ and $|v-r_{-\varepsilon}|\le d_{-\varepsilon}$. The [signed product identities](ward_polarization_projection.md) yield
$$
 \frac{\widehat\delta}{2Z_N^2p_+p_-}=u+v,\qquad
 \frac{\varepsilon P}{2Z_N^2p_+p_-}=r_\varepsilon v-r_{-\varepsilon}u,\qquad
 \varepsilon\frac P{\widehat\delta}=r_\varepsilon-(r_++r_-)\frac{u}{u+v}.
$$
If $d_\sigma\le d=\min(r_+,r_-)/4$, then $r_{-\varepsilon}/2\le u+v\le3r_{-\varepsilon}/2$. The signed numerator in these units is at least $r_+r_--d(r_++r_-)\ge r_+r_-/2$. For the quotient, $u/(u+v)\le d/r_{-\varepsilon}$ by $u\le d$, $v\ge r_{-\varepsilon}-d$, giving $\varepsilon P/\widehat\delta\ge r_\varepsilon/2$. Six full readings and four selected diagonals at one trial mass suffice for the finite sign certificate. Every ratio is invariant under multiplying all five readings of one spin by the same positive number. The corresponding mixed entries determine the exact finite value.

For $m=h/\beta$, $h\ne0$ fixed, the [Fourier traces](reflected_compact_endpoint_certificate.md) give the common fermion image combination for both selected diagonals at separated $s$ as
$$
 (1-\varepsilon a)e^{-s\omega_f}
 +(1+\varepsilon a)e^{-(N-s)\omega_f},\qquad
 a=(b-\cosh\omega_f)/\sinh\omega_f .
$$
For $w_i=1-\cos k_i$, $w=\sum_{i\;\mathrm{axes}}w_i$, $b=1+m+w$, the exact numerator is $2b(b-\cosh\omega_f)=2m+m^2+2mw+w^2+\sum_{i\;\mathrm{axes}}w_i^2$. On $|\boldsymbol k|\le|m|$ the four terms after $2m$ have total absolute value at most $2m^2$ in the cap, hence $\varepsilon a\ge0$ for $\varepsilon=\operatorname{sgn} h$. There $1-\varepsilon a\le1-a^2\le4|\boldsymbol k|^2/m^2$ since $\sinh\omega_f\ge\sinh|\log(1+m)|\ge |m|/2$. Off that region use $1-\varepsilon a\le2$. The backward coefficient is at most two and its exponential relative to the unweighted forward exponential is at most $e^{-(N-2s)|\log(1+m)|}$. The compact zero mode has only the backward weight in the selected diagonal for either sign. The forward shell sum gains $C/(N^2m^2)$ at $s=t,t\pm1$. Division by the [full-square lower bound](running_compact_spin_decay.md) proves (2).

The neighboring compact log slopes differ from $|\log(1+m)|$ by at most $C/N$ by the secants to $s\pm\lfloor N/12\rfloor$. With the prescribed positive amplitude and energy shift, $\beta r_\sigma\to |h|+D_\sigma>0$ while $\beta d_\sigma\to0$. The exact quotient identity then gives $\beta P/\widehat\delta\to\varepsilon(|h|+D_\varepsilon)$ for the comparison Grams. Applying the finite sign certificate to a physical running endpoint requires that endpoint's ten original readings to satisfy its inequalities.

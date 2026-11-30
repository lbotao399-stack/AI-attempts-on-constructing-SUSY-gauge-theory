# The filled-state anchor in the coherent temporal spin basis

The [earlier complete-current calculation, (7)–(12)](../../b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md), uses the physical fully occupied state and a one-hole witness. Its positive integrated overlap (10) also follows with both Clifford matrices and coherent rows expressed consistently in either spin basis. The coefficient stated immediately before (11) requires a correction.

In the [one-Majorana transfer convention (2)–(6)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/continuum_20261124/all_slab_majorana_transfer.md), $\gamma_0=\operatorname{diag}(I,-I)$ and $\lambda=(\epsilon\bar\psi^T,\psi)^T$. Thus the creation embedding is $J=\binom{\epsilon}{0}$, with upper block $\epsilon=i\sigma_2$. For a magnetic plane $k<l$ and electric direction $i$ the two resulting four-by-two matrices are
$$
 (\gamma_k\gamma_l)J=\binom{\sigma_k\sigma_l\epsilon}{0},\qquad
 (\gamma_0\gamma_i)J=\binom{0}{i\sigma_i\epsilon}.
$$
Every magnetic–electric matrix overlap vanishes before the link integral. The spin trace of the magnetic–magnetic overlap is $2\delta_{kk'}\delta_{ll'}$ on ordered planes. In the chiral basis the creation embedding is $U^*J$ with $U=i\left(\begin{smallmatrix}I&I\\-I&I\end{smallmatrix}\right)/\sqrt2$ from the [explicit frame change](full_current_fixed_band.md). The two four-by-two matrices are the same displayed matrices multiplied on the left by $U^*$, giving exactly the same overlaps. Applying chiral blades to the unchanged temporal embedding instead produces the Levi-Civita coefficient in the earlier fixture.

The filled bra annihilates $cF$; its matrix element of $F c^*$ against each one-hole vector equals that of $c^*$ since the full/full entry of the complete canonical density is exactly one. In this coefficient the differentiated annihilator still vanishes and the differentiated full/full matrix element is zero. Thus derivative, spatial weight and convolution scalar factors cannot produce a magnetic–electric overlap. After the spin, site and color contractions the full short-time witness is exactly
$$
 2\int dU\,v(U)(Kv^{1/2})(U)^2
       \sum_{\substack{x,j,k<l\\\mathrm{sites,\ colors,\ spatial\ planes}}}
            (F^j_{kl}(x;U))^2.
$$
This gives (10) in the full physical normalization. The subsequent positive clover bound uses precisely this integral. [Exact checks in both frames](check_full_current_fixed_band.py)

The same conversion checks the [original electric commutator square (2)–(4)](electric_commutator_window.md). Let $h$ be the two coefficient rows with site/color blocks $\sum_i i\sigma_i(D_i^j f)(x)$, where $f$ is the real plaquette test. Set $B=F^{-1/2}h cF^{1/2}$ in the original symmetric potential frame. In the temporal spin basis the four outputs of $[Q,f]$, after removal of $2/\beta$, are the column $(B_1,B_2,B_2^*,-B_1^*)^T$. Indeed the upper block uses $i\sigma_i c$ and the lower block uses $i\sigma_i\epsilon(c^*)^T$, with $i\sigma_i\epsilon=\epsilon\overline{i\sigma_i}$. Hence their ordered square sum is the sum of the two CAR anticommutators. Its exact scalar is $\operatorname{tr}_{\rm spin}(h B_m^{-1}h^*)$. The trace $\operatorname{tr}(\sigma_i\sigma_k)=2\delta_{ik}$ and spin independence of $B_m^{-1}$ give exactly the earlier $8\beta^{-2}\sum_i\langle D_i f,B_m^{-1}D_i f\rangle$ after restoring the primitive. This checks the commutator norm used in the local witness in the same coherent frame.

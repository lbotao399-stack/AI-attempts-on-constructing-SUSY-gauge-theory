# Certifying the sign on a whole temporal fiber

Wilson–Majorana B08.3, issue 149. Human operator Li Botao, calculation by OpenAI Codex. Input `f9217440b372fd8491032c0b62f4203ef662f6ef`. Fix the three spatial links at every site and time. Every fundamental temporal link can vary independently, including on the antiperiodic seam.

For each site $x$ take all twelve spatial plaquettes based at $x$, one for each of the four cyclic starts in each spatial plane. Write each unit plaquette quaternion as $(w,v)$, with $v$ its real three-component vector. Let $S$ be the sum of the twelve matrices $vv^T$, and let $e_2(S)$ be the sum of its three principal minors of order two. Set the quotient below to zero when its trace vanishes. The massless Wilson matrix obeys

$$
 \operatorname{Re}D_0\ \ge\
 \min_{x\ {\rm sites}}\frac{e_2(S(x))}{32\operatorname{tr} S(x)}\ I .
$$

Indeed for one spatial plaquette $p$, its adjoint transport obeys
$(I-\operatorname{Ad}U_p)^T(I-\operatorname{Ad}U_p)=4(|v|^2I-vv^T)$.
If $s_1\ge s_2\ge s_3\ge0$ are the eigenvalues of $S$, then
$(s_2+s_3)\operatorname{tr}S-e_2(S)=s_2^2+s_2s_3+s_3^2\ge0$.
Thus the sum of the twelve squared displacements of a color vector bounds its squared norm times $4e_2(S)/\operatorname{tr}S$. Telescoping the four covariantly transported bond differences around each loop costs a factor four by Cauchy–Schwarz. Each positive spatial edge belongs to four geometric spatial plaquettes, each visited from four roots. Summing the twelve tests over all roots therefore costs $4\cdot16$ times the sum of the squared spatial bond differences. The real part of the Wilson operator contains half that bond sum plus the nonnegative temporal energy. These real symmetric color inequalities hold componentwise for the complete complex spinor.

For a certified lower bound $g>1/2592$ in this inequality, all real masses $m\ge-1/2592$ satisfy

$$
 \sigma_{\min}(D_m)\ge g+m,\qquad
 \|D_m^{-1}\|\le(g+m)^{-1},\qquad \operatorname{Pf}(CD_m)/\operatorname{Pf}C>0 .
$$

The first two claims follow from the real form and Cauchy–Schwarz. Continuity from large positive mass gives the last claim at each temporal configuration. In particular the original signed vacuum integral over *any* positive temporal law with this spatial exterior has positive weight.

The [interval test](spatial_gap.hpp) normalizes each stored dyadic spatial quaternion, encloses the twelve holonomies, and rounds $e_2(S)/(32\operatorname{tr}S)$ down. It returns zero where the numerator cannot be certified positive. The [endpoint postpass](certify.hpp) uses the exact rational bare mass, the resulting inverse bound and an independently enclosed true residual. The [rational fixture](certify_check.py) uses noncommuting Hurwitz links. For each spatial plane its four based quaternion vectors enter the calculation independently. Their total yields $e_2(S)/(32\operatorname{tr}S)=1/8$ before and after the site-dependent spatial gauge rotation. Serial Clang at the negative endpoint and two-thread GNU C++ at the positive endpoint enclosed the four exact residual norms and all six exact rational readouts.

Altering a temporal link can change both the clovers and the measured sign of a Ward contraction. The Pfaffian positivity assertion concerns the vacuum orientation. It supplies neither the relative sea weights of distinct spatial fields nor the interacting sign of a Ward numerator.

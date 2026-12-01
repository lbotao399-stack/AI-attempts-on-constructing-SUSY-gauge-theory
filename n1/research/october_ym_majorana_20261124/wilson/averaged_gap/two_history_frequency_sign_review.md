# Joint energy signs of the two Ward histories

Issue 149, B08.3. Independent calculation by OpenAI Codex for Li Botao, base `0f9f422`. Use $m=-12/(25\beta)$, $3\mid N$, $g^2=4/\beta=K_0/\log N$, and a fixed integer separation $t\ge5$. Divide each spin Gram by $g^2$ and each two-history product by $Z_N^2g^4$, where $Z_N$ is the original signed vacuum.

**Weak convergence with derivatives.** At $s=t-1,t,t+1$, the positive matrix measure $\nu_s$ of each spin has $\int e^{-jE}\,d\nu_s(E)=G_\sigma(s+j)/g^2$ for separated gaps. These fixed moments converge by the [all-period theorem][all]. The [two-sided moment argument][moments] gives weak convergence after sending $E$ to $e^{-\max(E,0)}$. At $E>K>0$ the trace tail is bounded by $e^{-K}\operatorname{tr}\nu_{s-1}(\mathbb R)$. At $E<-\epsilon$ the bound is $e^{-(N-2s)\epsilon}\operatorname{tr}\nu_{N-s}(\mathbb R)$. Both bounding masses stay bounded. Thus bounded continuous tests of the signed energy itself converge. The exact derivative measure $\sinh(E)\,d\nu_t=(d\nu_{t-1}-d\nu_{t+1})/2$ inherits convergence. Polarization and multiplication of the two independent finite measures give convergence of both products. A hard filter is permitted whenever its discontinuity set has zero limiting trace-product measure.

For momentum $k$ let $b_i=1-\cos k_i$ and $B=b_1+b_2+b_3$. The massless pole formulas give $\cosh E_{\rm g}=1+B$ and $\cosh E_{\rm f}=1+(B+b_1b_2+b_1b_3+b_2b_3)/(1+B)$. At fixed $b_2,b_3$,
$$
 \partial_{b_1}\cosh E_{\rm f}
 =\frac{1+b_2+b_3+b_2^2+b_2b_3+b_3^2}{(1+B)^2}>0 .
$$
The total energy $E=E_{\rm g}+E_{\rm f}$ increases strictly with $|k_1|\in[0,\pi]$. Every energy level therefore has zero three-dimensional momentum measure. The pole densities are integrable also at zero. By slicing, every line $x+y=h$ in the two independent energies, and each boundary of a coordinate rectangle, has zero limiting trace-product measure.

**History ordering.** At energy $x$ use the [massless plane weights][residue] $U_x,V_x,H_x,J_x$ including the single-history phase space, with their common factor $e^{-tx}$ kept outside. Thus the full density is $S_\sigma=U-\sigma H$ and the electric-minus-magnetic density is $F_\sigma=V-\sigma J$. For plus energy $x$ and minus energy $y$ the numerator density, before the common exponential, is
$$
 \sinh x\,\sinh y\,[S_+(x)F_-(y)-F_+(x)S_-(y)] .
$$
Its half-sum with $x,y$ exchanged is
$$
 \sinh x\,\sinh y\,[U_xJ_y+U_yJ_x-V_xH_y-V_yH_x]\ge0,
$$
since $U\ge V\ge0$ and $J\ge H\ge0$. The determinant density in the same spin ordering is
$$
 S_+(x)\sinh y\,[S_-(y)+F_-(y)]
 +S_-(y)\sinh x\,[S_+(x)+F_+(x)]\ge0.
$$
The bracket $S_\sigma+F_\sigma$ has polarization weight $2[A(1-\sigma w/\sinh E_{\rm f})+C]$, with $A$ the electric square, $w/\sinh E_{\rm f}\in[0,1]$, and mixed coefficient $C\ge0$. Both limiting symmetric densities have strictly positive mass on every sufficiently small open interval of total positive energy. Consequently all fixed-order signed forward differences $(-1)^r\Delta^r$ of either limiting sequence are strictly positive. The matrix of these differences at gaps $t+i+j$, $0\le i,j\le d$, is positive definite for fixed $d,r$. Its quadratic form integrates a squared polynomial in $e^{-(x+y)}$ times $(1-e^{-(x+y)})^r$. Fixed-gap convergence transfers strict definiteness to sufficiently large physical periods for each fixed $t,d,r$.

**The hard threshold.** With $a>0$ the common leading density coefficient, the angularly integrated weights obey
$$
 U_x=a x^3[1+O(x)],\qquad
 V_x/U_x=x^2/40+O(x^3),\quad J_x/U_x=x^3/80+O(x^4),
 \quad H_x/U_x=O(x^5).
$$
Indeed $x=2|k|+O(|k|^3)$ with radial derivative $2+O(|k|^2)$ uniformly in direction. The leading transverse full weight is $4|k|^2$ per polarization. The angular mean of $(1+\sum_{i\ {\rm spatial\ axes}}(k_i/|k|)^4)/4$ is $2/5$. The ratio of the electric-minus-magnetic weight to the full weight has leading factor one quarter of that angular coefficient times $|k|^2$, and $J/U$ has half the pole factor whose mean is $|k|^3/5$. These are the original clover residues, with the physical derivatives contributing $\sinh x$ and $\sinh y$.

Integrating over $0<x+y\le h$ gives the following leading coefficients for the numerator divided by $h^{13}$ and determinant divided by $h^9$, respectively:
$$
 \frac{2a^2}{80}\frac{7!\,4!}{13!},
 \qquad 2a^2\frac{4!\,3!}{9!}.
$$
The integrands at leading order are $a^2 x^4 y^4(x^3+y^3)/80$ and $a^2x^3y^3(x+y)$. Thus the ratio divided by $h^4$ tends to $7/11440$ when the cutoff limit is taken first. In a spin-labeled rectangle with comparable positive $x,y$, the unsymmetrized density ratio is $xy(y-x)/40+O((x+y)^4)$. On $[3h,4h]\times[h,2h]$ its integrated ratio divided by $h^3$ tends to $-8523/29995$, by integrating $x^4y^4(y^2-x^2)$ and $40x^3y^3(x+y)$ on $[3,4]\times[1,2]$. Exchanging the spin bands reverses this leading coefficient.

**Literal row ordering.** Fixing the first energy in the original $s$ or $c$ row and the second in the $\tau$ row is another measurable prescription. From the [original row identities][rows] the densities of $c_1,c_2$ are $-2H,2U$, those of $\tau_1,\tau_2$ are $-\sinh x\,(U+V),\sinh x\,(H+J)$, and those of $s_1,s_2$ are $2\sinh x\,V,-2\sinh x\,J$. Hence the original ordered $s_2\otimes\tau_1-s_1\otimes\tau_2$ and $c_1\otimes\tau_2-c_2\otimes\tau_1$ give
$$
 \begin{aligned}
 &2\sinh x\,\sinh y\, [J_x(U_y+V_y)-V_x(H_y+J_y)],\\
 &2\sinh y\,[U_x(U_y+V_y)-H_x(H_y+J_y)] .
 \end{aligned}
$$
On $[h^4,2h^4]\times[h,2h]$ the leading pointwise ratio is $-x^3y^3/3200$, uniformly up to an additive $O(h^{16})$. The leading determinant density is $2a^2x^3y^4$. Writing $b_j=(2^{j+1}-1)/(j+1)$ for the integral of the $j$th power on $[1,2]$, the integrated ratio divided by $h^{15}$ tends to $-b_6 b_7/(3200 b_3 b_4)=-2159/277760$. On the exchanged rectangle the leading ratio is $x^4/80$, and the integrated ratio divided by $h^4$ tends to $b_7/(80b_3)=17/160$. In both cases sufficiently small fixed $h$ gives these strict signs in the physical observable eventually. The cutoff is taken before the limit in $h$. The [physical-cut bin review](physical_frequency_boxes_review.md) treats the spin filter at the later cut.

[all]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[rows]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md

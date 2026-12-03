# Three signed readings suffice for the negative Ward endpoint

Wilson–Majorana B08.3.3, [Issue 107][issue], input [2ae2e959][input]. Use the November [mass/current calibration][qcd] and [normalized marked reading][su5] with the original adjoint Majorana partition $Z_m$. The calculation uses the exact [physical midpoint measure][midpoint] for the electric and magnetic clovers, the temporal antiperiodic seam, and the [original two centered Ward identities][spin]. All six readings $c_1,c_2,\tau_1,\tau_2,s_1,s_2$ below are vacuum-normalized. Their three columns are the mass spinor, mixing current and supercurrent divergence. The subscripts select the scalar and temporal-gamma traces in that order. The original undivided determinants obey
$$
 P/Z_m^2=\tau_1s_2-\tau_2s_1,\qquad
 \widehat\delta/Z_m^2=c_1\tau_2-c_2\tau_1 .
$$

For a disjoint physical clock $t=N/3$ with $N-2t>1$ and positive full mass-spinor readings, fix a real $0<r<1$. On the full signed gauge integral, the three conditions
$$
 c_1-r c_2>0,\qquad \tau_1-r\tau_2>0,\qquad -(\tau_1+\tau_2)>0
 \tag{1}
$$
give the quantitative negative signal
$$
 \frac{-P}{Z_m^2}\ge
 \sinh\!\left(\frac{\log[(1+r)/(1-r)]}{N-2t}\right)
 \left[(-\tau_2)(c_1-r c_2)+c_2(\tau_1-r\tau_2)\right]>0 .
 \tag{2}
$$
The three tests are linear one-history expectations. The bound includes both independent integrations in the physical determinant.

## Thermal slopes at the same cutoff and mass

Write $p_\pm=(c_2\pm c_1)/2$ for the physical spin norms. Let $h=N/2-t$. The [positive midpoint matrices][midpoint] tested on the full electric-plus-magnetic source give one nonnegative measure of signed transition energies $E$. Its two spin readings have respective weights $e^{hE}$ and $e^{-hE}$. The centered time derivative $\partial$ multiplies these weights by $-\sinh E$ and $+\sinh E$, respectively. Normalize the positive $e^{hE}$ weights by $p_+$. Then the mean of $y=e^{-2hE}$ is $v=p_-/p_+$. With $\alpha=1/(2h)$,
$$
 f(y)=\tfrac12(y^{-\alpha}-y^\alpha)=\sinh E,\qquad
 \frac{-\partial p_+}{p_+}=\mathbb E f(y),\qquad
 \frac{\partial p_-}{p_+}=\mathbb E[yf(y)] .
$$
The neighboring physical clocks give finiteness of these moments. Since $0<\alpha<1$,
$$
 f''(y)=\tfrac{\alpha}{2}
 [(1+\alpha)y^{-\alpha-2}+(1-\alpha)y^{\alpha-2}]>0,\qquad
 (yf(y))''=-\tfrac{\alpha}{2}
 [(1-\alpha)y^{-1-\alpha}+(1+\alpha)y^{\alpha-1}]<0.
$$
Jensen's inequality gives two upper bounds
$$
 \partial p_+\le-p_+ f(v),\qquad \partial p_-\le p_- f(v).
 \tag{3}
$$
Equality in either requires the full-source transition measure to be supported on one energy.

The original identities $s_1+2\tau_1=\partial c_2$ and $s_2+2\tau_2=\partial c_1$ eliminate $s$ exactly:
$$
 P/Z_m^2=(\tau_1-\tau_2)\partial p_+-(\tau_1+\tau_2)\partial p_- .
$$
Conditions (1) give $\tau_2<0$ and $\tau_2<\tau_1<-\tau_2$. Both coefficients of the spin slopes are positive. Substitution of (3) gives $P\le f(v)\widehat\delta$. Since $c_2>0$ and $c_1/c_2>r$, one has
$$
 f(v)=\sinh\!\left(\frac{\log[(c_2+c_1)/(c_2-c_1)]}{N-2t}\right)
 >\sinh\!\left(\frac{\log[(1+r)/(1-r)]}{N-2t}\right)>0 .
$$
The bracket in (2) equals $-\widehat\delta/Z_m^2$, proving (2).

There is a further margin in the original scalar current Wronskian $W=c_1\partial c_1-c_2\partial c_2$. Put $X=-\partial p_+/p_+-f(v)$ and $Y=v f(v)-\partial p_-/p_+$. Both are nonnegative. Direct multiplication gives
$$
 W=2p_+^2(vX+Y),\qquad
 \frac{f(v)\widehat\delta-P}{Z_m^2}
 =p_+\big[(\tau_1-\tau_2)X-(\tau_1+\tau_2)Y\big].
$$
Consequently this last difference is bounded below by
$$
 \frac W2 \min\!\left\{\frac{\tau_1-\tau_2}{p_-},
                         \frac{-\tau_1-\tau_2}{p_+}\right\}
$$
and above by the same expression with the maximum. The [physical Wronskian floor][clock] applies on its running strip. Only (1) and the finite-cutoff spectral representation enter (2).

## Scope of the two slope bounds

Every pair of strict inequalities (3), for prescribed $p_\pm>0$, is attained by finite positive midpoint weights at the level of these four moments. To see this, keep the mean $v$ fixed. Add probability $\epsilon$ at $y$ and put the other $1-\epsilon$ at $(v-\epsilon y)/(1-\epsilon)$. As $y$ decreases to zero choose $\epsilon=y^{\alpha/2}$. The compensating atom tends to $v$, and the two Jensen differences $(X,Y)$ tend to $(+\infty,0)$. As $y$ increases to infinity choose $\epsilon=y^{-1-\alpha/2}$. The differences then tend to $(0,+\infty)$. Both differences are strictly positive for each nonconstant measure. The point mass at $v$ gives $(0,0)$. For any prescribed $X,Y>0$ the two large vectors eventually bracket its slope, and solving the two linear equations gives positive convex weights whose sum tends to zero. Fill the rest with the point mass. This realizes both moments exactly.

For atom probability $q_i$ at energy $E_i$, restore its midpoint full-source weight $w_i=p_+q_i e^{-hE_i}$. A real electric–full coefficient $d_i$ gives mixed weight $w_i d_i$. The equations for $(\tau_1+\tau_2)/2$ and $(\tau_1-\tau_2)/2$ have respective coefficients $-e^{hE_i}\sinh E_i$ and $e^{-hE_i}\sinh E_i$ on $w_i d_i$. Two distinct nonzero energies give independent columns. Assign their coefficients to fit any two mixing readings, setting the other $d_i$ to zero. The real positive definite matrix
$$
 w_i
 \begin{pmatrix}d_i\\1-d_i\end{pmatrix}
 \begin{pmatrix}d_i&1-d_i\end{pmatrix}
 +w_i
 \begin{pmatrix}1\\-1\end{pmatrix}
 \begin{pmatrix}1&-1\end{pmatrix}
$$
has exactly the required full and mixed weights, in the native electric–magnetic order. This is a representation of the projected moments at one clock. Membership in the Wilson gauge theory requires its actual signed means.

## Calibration on the four complete period-36 fields

At $m=-1/2592$, $\beta=4\log36$, $t=12$, the [archived solver and all fundamental lifts][fields] give the equal-field means
$$
 10^{12} c_1\in[9928716,9928756],\qquad
 10^{12} c_2\in[7060151,7060192].
$$
The physical condition $c_2\ge |c_1|$ follows from $p_\pm\ge0$ at this finite period. Thus at least one of those two mean coordinates differs from its physical value by at least $(9928716-7060192)/(2\cdot10^{12})$. This exceeds $12/10^7$. The earlier six-coordinate comparison box misses the physical cone. The numerator-only tolerance on $(\tau,s)$ still applies to that discrete law.

Keep equal probabilities within each of the original cold and hot field pairs. Give the hot pair total weight $7/125$ and take $r=39/40$. These are chosen comparison weights. Under independent changes up to $4/10^9$ in each of the six means, the [rational replay][check] gives
$$
\begin{array}{c|r}
10^{12}(c_1-r c_2)&[459,16337]\\
10^{12}(\tau_1-r\tau_2)&[859,16698]\\
-10^{12}(\tau_1+\tau_2)&[607251,623290]\\
10^{18}\widehat\delta/Z_m^2&[-26464,-1243]\\
10^{18}P/Z_m^2&[-30901,-20784].
\end{array}
$$
In this table the determinants are formed from the tested normalized numbers. **If only the four unrestricted mass and mixing coordinates lie in the corresponding box**, (2) already gives $10^{18}P/Z_m^2<-1243\cdot12/35$ on the original Wilson measure: $(1+r)/(1-r)=79>(7/5)^{12}$ and $[(7/5)-(5/7)]/2=12/35$. No supercurrent coordinate needs to be estimated for that inference.

Every six-coordinate point of the comparison box admits the preceding positive spectral representation. Fix the four values of $x=e^E$ to $1/10,9/10,19/10,9/4$. Solve for $w_i$ with columns $(x^6,x^{-6},-x^6\sinh E,x^{-6}\sinh E)$ and right hand side $(p_+,p_-,\partial p_+,\partial p_-)$. The weights are linear in the six measured coordinates. The exact extrema over the box occur at its 64 corners. The lower endpoints for $10^{18}w_i$ there are respectively $666,784138637,18226346682,2028583087$. The first and last columns suffice to fit the two mixing readings. Whether the three signs (1) hold on the unrestricted law at period 36, or on an entire construction family, is open.

Run the [complete field replay][replay] with Python assertions enabled. Human operator Li Botao. OpenAI Codex calculation. Distinct internal OpenAI Codex reviewers transfer_review and scope_review checked the thermal inequalities and the solver conventions, the four-field obstruction and the rational positive weights, respectively.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2ae2e959
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[midpoint]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md#opposite-orientations-in-one-physical-transfer-measure
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md#original-two-spin-algebra
[clock]: physical_clock_signed_low_overlap.md
[fields]: rhmc_ward_continued_fields.md
[check]: check_ward_thermal_calibration.py
[replay]: check_rhmc_ward_continued_fields.py

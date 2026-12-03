# Thermal admissibility of the complete Ward time orbits

Wilson–Majorana B08.3.3, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). At $m=-1/2592$, $\beta=4\log N$, $t=N/3$, use the mass, mixing and supercurrent columns of the [three-reading transfer calculation](three_readings_negative_ward_signal.md). The two histories in each determinant are independent draws. The following weights describe finite field populations.

## Period 42

Give chain 3 probability $h$ and chain 0 probability $1-h$. At each field average over all 42 source origins and integrate all fundamental lifts with their Wilson weights. The four earlier origins and the two source-field digests come from the [matched-field archive](rhmc_ward_continued_fields.md). The [sixteen completed jobs](ward_complete_origins42.json.xz) supply the missing 38 origins on each field. The [exact replay](check_ward_complete_origins.py) checks both field hashes, all solver intervals, job identities and the center-error bounds.

For $P/Z_m^2$ and $\widehat\delta/Z_m^2$ the Bernstein weights are $(1-h)^2,2h(1-h),h^2$, with $Z_m$ the signed partition used in the original readings. In units of $10^{-18}$ the enclosed coefficients are
$$
\begin{array}{c|rrr}
 & (0,0)&(0,3)&(3,3)\\\hline
P/Z_m^2 &[4627,4636]&[211817,211879]&[-1917991,-1917879]\\
\widehat\delta/Z_m^2 &[31447,31462]&[564518,564658]&[-3717177,-3716915].
\end{array}
$$
Each polynomial in the odds $h/(1-h)$ has opposite constant and leading signs and one positive zero. Direct endpoint evaluation gives
$$
18785<10^5 h_P<18791,\qquad 24779<10^5 h_{\widehat\delta}<24785.
$$
At the first zero $10^{18}\widehat\delta/Z_m^2\in[61779,61879]$. Both mass spin norms are positive throughout the unit interval. The centered slopes exclude this zero from the physical midpoint moment set.

In detail, $p_\pm=(c_2\pm c_1)/2$ are the spin norms and $\partial p_\pm$ their centered slopes. The [thermal slope inequality](three_readings_negative_ward_signal.md) implies
$$
 \partial p_-\le p_-\frac{(p_+/p_-)^{1/14}-(p_+/p_-)^{-1/14}}{2}.
$$
The function $(y^{1/14}-y^{-1/14})/2$ is strictly concave for $y>0$. At $y=x^{14}$ its derivative is $x^{-14}(x+1/x)/28$. Its tangent thus bounds the right side above by the linear form
$$
 x^{-14}\frac{x+1/x}{28}p_+
 +\left(\frac{x-1/x}{2}-\frac{x+1/x}{28}\right)p_- .
$$
With $x=10813/10000$ this form lies below $\partial p_-$ for every $10^5 h\ge12691$. At $h=0,12683/10^5$ the two strict thermal slope bounds hold on all 64 corners of each six-coordinate interval box. Convex mixing gives positive midpoint models throughout the interval between those two weights. The four-origin calculation gives $16049<10^5 h_P<16052$ and excludes all $10^5 h\ge13980$ by the tangent at $x=612/625$.

Widen each of the six complete coordinates by $10^{-8}$ independently. The first tangent still excludes $10^5h\ge16040$. Below this cut, bilinearity gives nonnegative Bernstein weights on the interval between zero and the cut. Bounding its three polarized coefficients gives
$$
 10^{18}P/Z_m^2\ge1166,\qquad 10^{18}\widehat\delta/Z_m^2\ge26323
$$
for every thermally admissible point of the widened segment. The unrestricted Wilson law would therefore have to leave this entire neighborhood to have nonpositive numerator at this period and mass.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review independently reconstructed the 84 field–origin readings, both zeros, the tangent exclusions and the widened determinant bounds.

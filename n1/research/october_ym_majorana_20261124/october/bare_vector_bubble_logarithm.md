# The regulated Wilson vector bubble on the unit annulus

Fix a simple gauge group $G$, a color $b$ and a fixed bare Wilson jar $H$ with $H.\mathrm{grey}$ and $H.\mathrm{fees}(\sigma,M)$, $\sigma>0$. Use the submitted transverse direction $te_0$ and mark $(\mathrm{coord}(1),b)$. Write $B_v,B_g$ for the raw second external derivatives of the vector and ghost $\mathrm{lowerJet}$ traces, and $T_v,T_g$ for the corresponding $\mathrm{upperJet}$ traces. At $0<\mu\le1$ the submitted $\mathrm{framePing}$, $\mathrm{rod\_plucked}$ and $\mathrm{Rally.coin}$ give the pointwise identity

$$
\mathrm{keelRay}(\mathrm{amena}(\mu,G,H.\mathrm{cast}),b,k)
=\frac14T_v-\frac12T_g+\frac12B_g-\frac14B_v .
$$

The extra jar in the submitted $\mathrm{Orion}$ construction is $(0,0,0)$, whose sum with $H$ is $H$. All four terms therefore use the same regulator and the same bare action. [Film, determinant and transverse Taylor weights](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Next/STATIONARY/OneLoop/Bubbles.lean#L154-L183)

Integrate real parts on $\mu<|k|\le1$ using $d^4k/(2\pi)^4$ and divide by $\log(\mu^{-1})$. The total coefficient is $-11G.\mathrm{casimir}/(24\pi^2)$. Indeed its difference from the integrated homogeneous pole is bounded by $D[2(1-\mu)+(1-\mu^2)]/(16\pi^2)$ for a fixed $D\ge0$. The weighted tadpole coefficient is zero, and the weighted ghost bubble coefficient is $-G.\mathrm{casimir}/(24\pi^2)$. Thus

$$
\lim_{\mu\downarrow0}\frac{-1}{4(2\pi)^4\log(\mu^{-1})}
\int_{\mu<|k|\le1}\Re B_v(\mu,k)\,d^4k
=-\frac{11G.\mathrm{casimir}}{24\pi^2}
+\frac{G.\mathrm{casimir}}{24\pi^2}
=-\frac{10G.\mathrm{casimir}}{24\pi^2}.
$$

Removing the determinant weight $-1/4$ gives $5G.\mathrm{casimir}/(3\pi^2)$ for the raw vector bubble. [Matched total shell](OctoberMomentumShell.lean) · [Regulated ghost bubble](OctoberGhostContinuum.lean) · [Regulated tadpoles](OctoberBareTadpoleShell.lean) · [Vector extraction](OctoberBareVectorLogarithm.lean)

[Kernel check](bare_vector_logarithm_replay.json) · [Independent AI scope review](bare_annulus_channels_scope_review.md)

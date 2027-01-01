# One Pfaffian for two independently resolved lines

[Statement](README.md) · [Sources](SOURCES.md) · [Checks](REPLAY.md)

## 1. Exterior expansion and the endpoint

Start with four ordered source rows $f,g,h,k$. On the original ket, removal of the last source gives three insertions with the alternating signs. Using antisymmetry of the original charge inverse, [four_word](SeaFour/Wick.lean) reads at $m>0$

$$
 W_m=p_m\big(L_m(f,g)L_m(h,k)-L_m(f,h)L_m(g,k)+L_m(f,k)L_m(g,h)\big),
$$

where $L_m(f,g)= fD_m^{-1}(-C)g^{\mathsf T}$ uses the native charge matrix $C$. This is the field word in its stored order. For four slots the source order sign is also positive. For each right field $g$ set $k_g^*=(-C)g^{\mathsf T}$, as in [Param](SeaFour/Param.lean). The partner operation returns $g$ and preserves its counting norm. Insert the complete resolution of unity independently in each of the two lines. The first height always belongs to the line containing the first field.

Write $s_c=\sqrt{1-c^2}$ and $r_c(m)=\sqrt{c^2+m^2s_c^2}$. The native [fourth-power identity](../overlap_d01_vacuum_comparison_20261231/SeaRatio/Fourth.lean) expresses $p_m^4$ as the product of $r_c(m)^2$ over complex eigenvectors with multiplicity. Each interior height has multiplicity divisible by four. The zero height, if present, has even multiplicity $k_0$. Use only that evenness here.

For a pair $(c,d)$ withdraw two eigenvectors at each selected height below one. A repeated height needs four copies. The unit height has factor one and requires no withdrawal. The [rank argument](SeaFour/Rank.lean) leaves exactly one exception on the two spectra, namely $c=d=0$, $k_0=2$. Otherwise the remaining product to the power $1/4$ defines $R_{cd}(m)$ and

$$
 p_m=R_{cd}(m) r_c(m) r_d(m).
$$

Positivity fixes the root at positive mass. The real remainder is nonnegative, continuous and increasing in the weak sense on $[0,t]$. The proof also works for the noncanonical choice of the withdrawal made by Lean. Extend the withdrawal equality to polynomials in mass and count orders at zero. A zero eigenvector contributes order two. Thus the exact count of zero eigenvectors removed is $2\mathbf1_{c=0}+2\mathbf1_{d=0}$. By [survives](SeaFour/Survivors.lean), the real remainder at zero is positive precisely when this count equals $k_0$.

In the exceptional cell the restricted skew pairing has rank at most two by its full spectral sum. Its four-row Pfaffian vanishes. [Plane](SeaFour/Plane.lean) proves this directly using the two selected eigenvectors and [Minor](SeaFour/Minor.lean). Assigning zero to all three components of this cell therefore preserves their **sum**. For a general two-dimensional alternating form, independent constant weights on the three matchings preserve this cancellation for all rows exactly when the weights agree. Take the row lists $(e_1,e_2,e_2,e_1)$ and $(e_1,e_1,e_2,e_2)$ for necessity. The unremoved residue has size proportional to $1/m$ when $p_m=m$ on this plane. [Sharp](SeaFour/Sharp.lean) proves the universal multiplier criterion and unboundedness for unequal weights. This tests the algebra under the even-kernel hypothesis. It makes no assertion about the probability of a rank-two kernel in the interacting ensemble.

For every available cell use the continuous representative in §2. Recombination first gives the literal word at all positive masses. The original finite Berezin word is polynomial, so equality at zero follows along the original positive grid by [Endpoint](SeaFour/Endpoint.lean). There is no inverse at zero in this proof. At $k_0=2$ only cells with exactly one kernel height can contribute. At $k_0=4$ only the double kernel can contribute. At $k_0>4$ the word vanishes. These are support statements. The surviving row factors can vanish too. See [Rule](SeaFour/Rule.lean).

## 2. Bounds along the mass path

Abbreviate $C_c=fE_c k^*$ and $G_c=\|E_cf^*\|\,\|E_ck^*\|$. For $c>0$ set

$$
 T_c=\frac{fE_cK_1 k^*-s_c^2 C_c}{c},\qquad
 Y_c(m)=\frac{c}{r_c(m)}T_c+\frac{m s_c}{r_c(m)}s_c C_c.
$$

At $c=0$ take $Y_0(m)=C_0$ throughout. The affine numerator of the normal overlap resolvent gives $Y_c(m)=r_c(m) fE_cK_m k^*$ for $m>0$. The restricted norm of $K_m$ is $s_c/r_c(m)$, hence $|Y_c|\le s_cG_c$ up to zero by continuity. This also bounds $T_c=Y_c(0)$ for $c>0$. The two coordinates in the display move monotonically in opposite directions within $[0,1]$. Their variations cost at most one each. Thus the length of $Y_c$ along any sorted finite list costs at most $2s_cG_c$. See [Turn](SeaFour/Turn.lean) and [Curve](SeaFour/Curve.lean).

Multiply $Y_c$ by $(1-\theta m)\alpha$ and add $r_c(m)\gamma C_c$. The resulting line has size at most $(s_c+r_c(t))G_c$ and variation at most three times that bound. Multiply both cleared lines by $g R_{cd}$. For two paths with size bounds $A,B$ and variation bounds $uA,vB$, the product has variation at most $(u+v)AB$ by the two-term telescoping identity. The remainder costs one, so the resulting cell has size at most

$$
 H_{cd}=d_t(1+s_c/r_c(t))G_c(1+s_d/r_d(t))G'_d
$$

and variation at most $7H_{cd}$. Here $G'_d$ uses the second line. The nonincreasing positive ratio $Z_0/Z_m\le1$ adds at most $H_{cd}$. [Variation](SeaFour/Variation.lean) and [Sea](SeaFour/Sea.lean) include degenerate lists, repeated heights, excluded cells and zero gauge density.

## 3. Summing with correlated row choices

For each height set

$$
 X_c=(1+s_c/r_c(t))\bigg(\sum_i\|E_c f_i^*\|^2\bigg)^{1/2}
$$

and define $Y'_d$ using the second family. Cauchy on the coefficients and orthogonality of the projections give

$$
 d_t\sum_c X_c^2\le2E_F,\qquad d_t\sum_d (Y'_d)^2\le2E_H.
$$

The identity for the weighted part follows from the same restricted norm used in §2, with equality on every vector after projection. Now apply one Cauchy inequality on the **product** of the two spectra, using the right rows from (1) of the [statement](README.md). This gives

$$
 \sum_{cd} H_{cd}\le 2B\sqrt{E_F E_H}\le B(E_F/R+R E_H).
$$

The argument also works for $d_t=0$, without division. [Fan](SeaFour/Fan.lean), [Power](SeaFour/Power.lean), [Tensor](SeaFour/Tensor.lean) and [Joint](SeaFour/Joint.lean) implement this estimate. The choices in a cell need no compatibility with those in neighboring cells. Summing the larger of the three charges per cell and taking the supremum gives (2). Use integrable upper bounds on the two powers in the last display.

For a pair of fixed right rows the double sum of their projected squared norms factors by Parseval. Each of the three matchings has its own copy of the same budget, hence total size at most $3A$ and total variation at most $21A$, or $24A$ including the change of divisor. [Order](SeaFour/Order.lean) multiplies a defect moved from zero-based position $i$ to the front by $(-1)^i$. No bound on the two unsubtracted first rows is needed for the difference.

At fixed masses assume strong measurability up to completion. The size estimate then supplies integrability. Pass the triangle inequality inside each increment of any finite partition, interchange a finite sum with the integral, and apply the bound before summing any signs. Multiplication by $Z_0/Z_m$ and final division by $Z_0$ give the normalized physical response. See [Average](SeaFour/Average.lean), [Normalize](SeaFour/Normalize.lean) and [Response](SeaFour/Response.lean). The list in this last statement is a list of common external masses. Record-dependent lists are allowed inside the pointwise envelope.

## 4. Constants

Use $B=aP$ and write a power budget in the form $C x^2 P/a$. For a measured family take $(C,x)=(2,a)$. For retained data take $(3,1)$ using $2P/a+aP\le3P/a$. For a defect take $(2,\delta+a)$ using $2\delta^2P/a+aP\le2(\delta+a)^2P/a$. For a second budget $E y^2 P/a$, choose $R=x/y$. This gives $(C+E)xyP^2$ and all four entries in the table. Monotonicity of $Z_m$ gives the conversion to units of $Z_0$ at the half probe. These steps are [Join](SeaFour/Join.lean), [Scales](SeaFour/Scales.lean) and [Applied](SeaFour/Applied.lean).

# Ordered raw pairs and the two scalar contacts

This is a finite-cutoff argument for the observable in `Paper.Target`. The starting point for local additive deformations is the [fixed-local source discussion in packet 140](../native_referee_source_packet140_20261230/PR1639-target-hard-two-literal-massless-fixed-local-additive-Pf-source-receiver-dec30.md). Here the parameters may vary independently by charge pair. The proof uses the matrix lemmas of [packet 103](../native_physical_referee_packet103_20261230/Step08SelfdualDecomposition.lean) and [packet 104](../native_referee_linear_gaussian_packet104_20261230/Step08GaussianPfaffianNonnormal.lean). In particular it needs the Pfaffian identities beyond normal matrices. No estimate on the inverse of a field-dependent compression is used.

## 1. The auxiliary sign argument

Let $C$ and $J$ be `onSpin chargeConj` and `onSpin realForm`. For one regular link field and seam let $D$ be the overlap. If $i$ is a charge-pair label, $H$ has the same real entry $h_i$ at both positions in that pair. [Diagonal](TargetLocalPairMass/Diagonal.lean) proves $H^T=H$, reality and commutation with $C,J$.

For $s$ between zero and one let $K_s=(1-s)I+s(D+H)$. These matrices satisfy $K_s^TC=CK_s$ and $J\overline{K_s}=K_sJ$ by [Path](TargetLocalPairMass/Path.lean). Set
$$
f(s)=\operatorname{Pf}(CK_s)/\operatorname{Pf}(C)
$$
in the fixed pairing order. The denominator is nonzero. Congruence with $J$ gives the same determinant factor in the conjugates of the numerator and denominator, so $f$ is real. Also $f(0)=1$ and $f(s)^2=\det K_s$. See [Orientation](TargetLocalPairMass/Orientation.lean) and [the real charge square](../native_referee_linear_gaussian_packet104_20261230/Step08PfaffianRealCharge.lean). Normality of $D$ does not by itself give normality of $D+H$.

The representation $D=(I+A)/2$ with $A$ unitary gives
$\Re(v^*Dv)=\|v+Av\|^2/4\ge0$. For all $h_i\ge0$, the diagonal form $v^*Hv$ is nonnegative. Thus $\Re(v^*K_s v)\ge(1-s)\|v\|^2>0$ if $v\ne0$ and $0\le s<1$. The determinant cannot vanish there. Continuity gives $f(1)\ge0$, with equality allowed. The proofs are [Accretive](TargetLocalPairMass/Accretive.lean), [Interior](TargetLocalPairMass/Interior.lean) and [Positive](TargetLocalPairMass/Positive.lean).

## 2. Extracting complete pairs at zero

For $i=(x,a,\pm)$ write $e_i=\lambda_{i,0}\lambda_{i,1}$ in the precise order of `Paper.pairs`. The factor $1/2$ in the quadratic form cancels against the two oriented terms. Thus $\mathrm{form}(CH)=\sum_i h_i e_i$ and $e_i^2=0$. Adding $t$ to $h_i$ multiplies the Grassmann Gaussian on the right by exactly $1+t e_i$. This uses the finite exponential of commuting even elements, as proved in [Axis](TargetLocalPairMass/Axis.lean) and [Affine](TargetLocalPairMass/Affine.lean).

For any ordered list $L$ let $f_L(h)$ be the Berezin reading of this Gaussian times the indicated ordered product, divided by the fixed `massIntegral`. For the empty list the nonnormal Gaussian identity makes this the Pfaffian quotient just proved nonnegative. For any list,
$$
 f_L(h+t\,\mathbf1_i)=f_L(h)+t f_{i::L}(h).
$$
An affine complex-valued function that is real and nonnegative for all $t\ge0$ has real nonnegative slope. Induction with $h$ arbitrary nonnegative proves $f_L(h)\ge0$, including repeated labels. See [Slope](TargetLocalPairMass/Slope.lean) and [Ordered](TargetLocalPairMass/Ordered.lean).

Evaluate now at $h=0$. Only the coefficient $f_L(0)$ is used in the physical reading. If the Wilson weight is zero the corresponding density is zero. Otherwise the original cutoff gives regularity of `fermionLinks`. Apply the result with `opposite N`, multiply by the nonnegative Wilson weight and divide by $Z_0/\mathrm{massIntegral}>0$. This proves the density inequality without dividing by $\operatorname{Pf}(CD)$ on any field. Integration gives [read_nonneg](TargetLocalPairMass/Density.lean). The full contact comparison uses only sums of finitely many such readings.

## 3. Returning to the literal mass

At one site $R_x=2\sum_{i:\,x(i)=x}e_i$ by the spin and colour calculation in [Sites](TargetLocalPairMass/Sites.lean). Both $m_x=[R_x]$ and $[R_xR_y]$ are nonnegative, also for $x=y$. From the original first coefficient and the unit reading,
$$
\sum_x m_x=12V+2|b|.
$$
See [Sum](TargetLocalPairMass/Sum.lean). Expanding the **single** word $(R_x-12)(R_y-12)$, multiplying by $g_{xy}/8$ and summing gives the exact identity in [the statement](README.md). No product of expectations appears. In the linear cost, one term is summed by rows and the other by columns. The constant costs at most $18D_*V$. Both linear terms together cost at most $3D_*(12V+2|b|)$. For $0\le g\le1$ we may take $D_*=V$.

## 4. The fixed-radius comparison

Let $U(h)$ be the positive raw sum for the indicator of periodic distance less than $h$ and $T_r$ the signed reading for the [smooth-test mask](../target_bilinear_contacts_20270101/TargetBilinearContacts/Mask.lean) of width $r$. The mask of width $h/13$ is bounded above by that indicator, which is bounded above by the mask of width $h$. Both inequalities are pointwise. [Geometry](TargetLocalPairMass/Geometry.lean) and [Ball](TargetLocalPairMass/Ball.lean) therefore give
$$
 T_{h/13}\le U(h)+18V^2,\qquad U(h)\le T_h+3V(12V+2|b|).
$$

Fix the period and the physical radius before varying the cutoff. Suppose the separated readings of the bare representations associated with this same array are bounded. For every recovering row $r$ take $B\ge\max(1,V,a^{-4}\sum|r_i|)$. If $U(h)\le B^2$, then $T_{h/13}\le19 B^2\le(5B)^2$. [The earlier comparison](../target_bilinear_contacts_20270101/TargetBilinearContacts/Array.lean) at scale $5B$ implies a response price $\le(3+C_1)B$ for an adjusted constant $C_1$. In the reverse direction a price $\le B$ implies $|b|\le B$, $|T_h|\le(3+C_2)B^2$ and hence $U(h)\le(45+C_2)B^2$. These constants are selected before the cutoff-dependent row and budget. They may depend on the period, width and array.

The final [forward panel](TargetLocalPairMass/Final.lean) retains the exact separation and polynomial-cost hypotheses of the earlier result. None of these inequalities supplies the actual local input, the row growth or the separated-array assumption. The argument uses no energy selection or limit theory.

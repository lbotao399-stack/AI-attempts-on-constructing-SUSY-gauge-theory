# Nonnegative raw pair insertions in the original massless law

For every real coupling and every `IsCutoff`, an arbitrary ordered product of **complete charge pairs** in the original order of `Paper.pairs` has nonnegative density after division by the same original vacuum. The result includes singular fields. A consequence for the [bilinear contacts](../target_bilinear_contacts_20270101) compares the shifted mass product with a positive sum at the same fixed physical radius. The volume cost is explicit.

## Auxiliary variables and the physical operator

The separate parameters $h_i$ first appear in [slotMass](TargetLocalPairMass/Diagonal.lean). The deformation $D+\operatorname{diag}_{\rm pairs}h$ in [the sign argument](TargetLocalPairMass/Positive.lean) is an auxiliary generating function. It is outside the single-mass family of `Paper.Target`. Only coefficients at $h=0$ enter the physical comparison. [unshifted](TargetLocalPairMass/Ordered.lean) sets every parameter to zero **before** the [density and gauge integral](TargetLocalPairMass/Density.lean). Neither the link law nor the original massless denominator is varied.

The pair indexed by $(x,a,+)$ uses spins $(0,1)$ and the pair indexed by $(x,a,-)$ uses $(3,2)$. In particular the second ordering is reversed. [raw_site](TargetLocalPairMass/Sites.lean) proves the sum of these six pair products with coefficient two equals the actual unshifted mass $R_x$. A repeated pair contributes zero. The result does not assert positivity of arbitrary individual Grassmann monomials.

## Exactly which contacts are removed

Write $m_x=[R_x]$, $b$ for the first centered mass coefficient and $V$ for the number of coarse sites. For any real nonnegative site mask $g$ with row and column sums at most $D_*$, put

$$
U_g=\tfrac18\sum_{x,y}g_{xy}[R_xR_y],\quad
T_g=\tfrac18\Re\sum_{x,y}g_{xy}[(R_x-12)(R_y-12)] .
$$

[identity](TargetLocalPairMass/Charges.lean) keeps both scalar contacts,

$$
T_g-U_g=18\sum_{x,y}g_{xy}
        -\tfrac32\sum_{x,y}g_{xy}(m_x+m_y).
$$

[The two one-sided bounds](TargetLocalPairMass/Costs.lean) give $T_g\le U_g+18D_*V$ and $U_g\le T_g+3D_*(12V+2|b|)$. They include all coincident sites. No first coefficient is discarded.

[Ball](TargetLocalPairMass/Ball.lean) uses the strict torus window of physical distance $<h$ for every **fixed** $d,h>0$. The two auxiliary smooth masks have widths $h/13$ and $h$. Both comparisons concern the same hard window. [Forward](TargetLocalPairMass/Forward.lean), [Converse](TargetLocalPairMass/Converse.lean) and [hard_panel](TargetLocalPairMass/Final.lean) transfer the estimate to the original common array at a scale covering the recovering-row cost, one and **the volume**. These applications assume the separated bare-word bounds. The physical local bound uniform in the cutoff is still open.

[Proof and scope](PROOF.md) · [Lean import and audit](CheckLocalPairMass.lean) · [Reproduction](RECEIPT.md). This is research on #1639 and adjoint #305. No clause of `BareListInputs` or score changes.

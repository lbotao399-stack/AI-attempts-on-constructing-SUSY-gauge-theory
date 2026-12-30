# The sign of the overlap index in a centered word

At zero mass fix a link configuration of nonzero density and write $A=CD$, $Q_5=\Gamma(I-D)$. Let $R$ act on the labels in the row family and suppose
$$F\Gamma=R^T F.$$
The condition allows a non-diagonal action on a row subspace. There is no rank assumption on $F$.

## An infinitesimal symmetry of the entire border

Keep the [skew form](WardContactShear.lean)
$$L=\begin{pmatrix}A&F^T\\-F&FCF^T\end{pmatrix}.$$
If its off-diagonal rows transformed by chirality alone, the factor $I-D$ in $Q_5$ would leave a residual. The [extended generator](WardContactSymmetry.lean) has an upper-right block that cancels it,
$$
 T=\begin{pmatrix}Q_5&-CF^TR\\0&-R\end{pmatrix},
 \qquad T^TL+LT=0.
$$
For the upper-left block [Axial](WardContactAxial.lean) uses the existing overlap identity $Q_5^T A=-A Q_5$. For the upper-right block,
$$
 Q_5^TF^T+A(-CF^TR)=(I-D^T)F^TR+D^TF^TR=F^TR
$$
by $AC=-D^T$. This cancels $-F^TR$. The lower-right block cancels by skewness of $C$ and the presence of the contact $FCF^T$. All three checks are on the same finite background.

## Taking the trace

If $W_0(F)\ne0$, the [border identity](WardContactBorder.lean) and the [order and shear identity](WardContactOrdering.lean) give $\det L\ne0$. Multiply the infinitesimal equation on the right by $L^{-1}$ and take the trace. Cyclicity gives $2\,\mathrm{tr}\,T=0$. Hence
$$
 \mathrm{indexValue}(U)=\mathrm{tr}\,Q_5=\mathrm{tr}\,R.
$$
The equality on the left uses the original [finite index theorem](../mass_gap_u02_finite_measure_20261228/OverlapIndex.lean). [Selection](WardContactSelection.lean) gives three forms.

* `index_trace` is the full statement on a row family.
* `index_sum` specializes to $R=\mathrm{diag}(s_i)$ with integer entries. In particular $k=0$ forces index zero on nonvanishing vacuum backgrounds.
* `charge_support` inserts the exact signed-index indicator in the gauge-weighted integrand of the original centered read. It includes zero-density configurations by direct multiplication.

The implication has one direction. The right signed index does not force a coefficient to be nonzero. The calculation supplies neither the distribution of this index nor a continuum chiral relation with a nonzero constant.

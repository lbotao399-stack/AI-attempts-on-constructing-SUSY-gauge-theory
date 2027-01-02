# Exact common wave multiplier of actual free particle and hole ends at all aliases

Main 45ce40323324dbb3897467e97e394b13cbe824d3. Original Rectangular(6),(7), ScheduleBands(2), actual free special Gram and exact wave/mass result. The algebra works on every actual ordinary variable filter with its own correct input reference graph and output alias-compressed graph, as well as the fixed first soft step. This is a free-end identity, not a bound on arbitrary curved P1/Graph/Log or the complete selected one-step source.

## 1. Literal block inverse and physical ends

At real lifted coarse momentum p!=0, let X be the direct sum of actual fine graph matrices X_r at the true alias momenta and X_H=S0 X S0* the original output reference graph. Both are those of the actual accumulated variable filter, not a single-box replacement of the incoming history. Each X_r*X_r=|v_r|² I and X_H*X_H=|v_H|² I on its two-spin space with passive color. The actual free S_z=e^(z/2)S0 contains its one original wave. Write D=(I+e^z X_H X_H*)^-1 and use graph normalized bases as in the original actual A compression. The unnormalized first block inverse is exactly
```
 [[I-S_z* X_H* D S_z X, S_z* X_H* D],
  [-D S_z X, D]].
```
This is the Schur inverse of [[I,-S_z* X_H*],[S_z X,I]], with S_z X S_z*=e^z X_H. Returning the normalized graph bases to the original physical spaces cancels the corresponding inverse normalization factors and yields the literal physical inverse rows
```
 K_phys=(I,X)^T [I-S_z* X_H* D S_z X, S_z* X_H* D],
 T_phys=(-X_H*,I)^T D [-S_z X,I].
```
Retain original order and no projected spin inverse.

The actual particle end E_p*=T_phys A_F restricted to fine alias r, acting on its full plus/minus spin, is therefore
```
 E_p*(r;z)=(-X_H*,I)^T [t_r(z)/(1+e^z |v_H|²)] [-X_r,I].
```
Here t_r(z)=e^(z/2)t_r from the original true scalar box coefficient (in a real centered lift; any original alias phase is carried, not changed by the wave). For the actual hole end use E_h=K_phys A_G H, since the actual free incoming displacement is zero. Let pi_+ H denote the plus component of the original coarse projection. From pi_- H=X_H pi_+ H we obtain
```
 E_h(r;z)=(I,X_r)^T conjugate(t_r(z))
          [(I+X_H*X_H)(I+e^z X_H*X_H)^-1] pi_+ H.
```
Indeed the middle factor before simplification is I+(1-e^z)X_H*D X_H; this equals the displayed ratio. With fixed real z the conjugate affects only the original phase, and on analytic complex continuation its wave multiplier is e^(z/2), not conjugated z. The original physical column/frame fixes those phases once.

Both alias blocks, with their **actual endpoint orientations unchanged**, are multiplied relative to zero wave by precisely the SAME scalar
```
 R_z(p)= e^(z/2)(1+|v_H(p)|²)/(1+e^z |v_H(p)|²)
       = e^(z/2)/(d_H(p)+e^z(1-d_H(p))).
```
This is an exact operator identity on each alias, including an alias with t_r=0. It is not merely a product of inequalities or an inserted additional wave factor. At the lifted p=0, H=P_- and d_H=0, the direct actual inverse block argument of the preceding special proof gives R_z=e^(-z/2), principal t0 inverse and zero nonprincipal ends. For general actual ordinary variable filters the corresponding input principal occupied P also equals minus and its nonprincipal aliases are away from the sole pole, so the same argument applies. The actual physical AP sampling never inserts a zero mode; this is the analytic lifted reference limit.

## 2. Exact singular values and uniform trial-wave dependence

On p!=0 the two nonzero spin singular values (each with passive color multiplicity) of each rectangular alias block above are equal, with common magnitude
```
 a_r(p,z)= |t_r(z)| sqrt[(1+|v_r|²)(1+|v_H|²)]/(1+e^z|v_H|²).
```
For the particle formula use the coisometry of [-X_r,I]/sqrt(1+|v_r|²) and isometry of (-X_H*,I)^T/sqrt(1+|v_H|²). For the hole formula pi_+ restricted to H has singular value sqrt(d_H), giving the same expression. At fixed nonzero t_r the real log derivative of a_r is 1/2-e^z |v_H|²/(1+e^z |v_H|²), lying in [-1/2,1/2]. Equivalently the exact real multiplier satisfies
```
 exp(-|z|/2) <= R_z(p) <= exp(|z|/2),
 |partial_z log R_z(p)|<=1/2.
```
These uniform constants do not depend on the ratio or any prior accumulated width.

The original ScheduleBands canceled-pole d_H(p) is analytic on a fixed strip with bound C_j determined by the current order and its neighbors BEFORE choosing the ordinary L. On that strip the same literal multiplier R_z=e^(z/2)/[1+(e^z-1)(1-d_H)] is analytic for a sufficiently small common |z|<=r_j chosen from C_j alone; its denominator is bounded away from zero uniformly in L. Thus R_z-1 and its wave/position derivatives on smaller strips have O(C_j |z|) bounds for the difference, and C_j for fixed differentiated wave orders. Fourier shift gives coarse-cell convolution weights with these bounds in a fixed smaller positive exponential rate. Multiplying the exact free row by R_z corresponds to that one coarse convolution. Original weighted open-end row/column moment bounds at zero wave therefore persist at the same before-L order in the actual wave disk, with their difference multiplied by O(C_j |z|); use spare position moments and ordinary convolution submultiplicativity. The physical alias and endpoint phases already in the old row are preserved. No second wave norm or extra slot weight is allowed.

This proves the genuine **free** wave factor on the whole actual open-end source for one ordinary or fixed special step, and in particular explains the previous exact principal same-type mass factor e^-z. For the curved actual repaired W/X/Vstar/Ustar worker the corresponding row is not given by this scalar multiplication alone; one still must control its actual new contour/ratio/marked difference. The original full source fits and selected hCost/hIso/geometry remain separate. No physical mass gap or exact nonflat extension claimed.

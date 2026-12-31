# Two limits of the scalar argument

## Why the signed subtraction matters

Suppose a kernel carries just one mass factor, $p_s=s$, with $0<x<z=t$. In this block $K_s=I/s$. The difference $p_z K_z-p_x K_x$ vanishes identically. With $x=t/4$, deleting the cross term from $S$ in [the proof](README.md) would give $2(1-x/t)^2=9/8$ for $S w_t^2$, above $p_t(p_t-p_x)w_t^2=3/4$. This is a failure of the resulting **upper-bound argument**. The signed quantity itself is zero.

## Why a square root of the size can occur

Consider the [four-dimensional quartet](../overlap_d01_all_record_pairs_20261231/LIMITS.md) with $J^2=-I$. For sign $\sigma=\pm1$ and parameter $v\ge0$ its off-diagonal entry $(1,3)$ of $K_s$ is $-\sigma v/(1+s^2v^2)$, and its vacuum is $(1+s^2v^2)/(1+v^2)$. All heights are positive and each block satisfies the original circle, grading and charge identities. This is a finite algebraic ensemble without the Wilson link map.

Take $b=3n^4$ such quartets. Let $d$ divide $b$, $1\le d\le n^4$, and partition the blocks into $d$ groups with $m=b/d$ blocks apiece. Fix $0<\gamma\le1/4$ and $y=\gamma/n^2$. Under the **zero-mass vacuum law**, use a rare type of probability $\gamma^2$. In it one group, chosen uniformly, has all its blocks at $v=\sqrt d/(2\gamma)$ with a fair common sign. The remaining groups have parameter zero. Outside this type all blocks have parameter zero. One strictly positive underlying probability on these finitely many records realizes the law. Divide the specified probabilities by the zero-mass Pfaffian of each record and renormalize once. Use that same probability at every mass.

Every deterministic coordinate has the same mean energy, and the averaged Hermitian form is scalar on arbitrary deterministic rows. Indeed every slot is equally likely to be active and the Hermitian part is a scalar matrix within any block. At the probe

$$
Z_y/Z_0-1=\gamma^2\left[(1+d/(4n^4))^m-1\right]\le3\gamma^2,
$$

since $md/(4n^4)=3/4$ and $(1+u)^m\le(1-mu)^{-1}$ for $0\le mu<1$.

Prescribe just one first coordinate in a representative block of each group, a support of size $d$. On a rare record choose the representative of the active group as the first row and the third slot of the same quartet as the second. Use the observed sign on that record and zero elsewhere. This selects one entry even when many blocks have identical height. The complete projection gives the same entry. At $t=y/2$ put $h=1+d/(16n^4)$. With the common zero-mass divisor the change from zero is exactly

$$
\gamma^2 v (h^{m-1}-1)
\ \ge\ \frac{\gamma\sqrt d}{2}\frac{(m-1)d}{16n^4}
\ \ge\ \frac{\gamma\sqrt d}{16}.
$$

The last step uses $b-d\ge2n^4$. Thus (1) has the right dependence on $d$ under these algebraic inputs. In particular $d=n^4$ and $\gamma=n^{-2}$ allow a nonvanishing change even though the vacuum excess is $O(n^{-4})$. This example supplies no lower bound for the interacting gauge measure.

## Exact checks

[The rational script](selections.py) uses the parent quartet matrices. It checks the single underlying probability and both comparison bounds for 81 parameter triples with square $d$, including 486 exact block evaluations. It also tests the scalar chord at 5,400 ordered positive mass triples and height and weight choices. These latter checks use a monotone spectator multiplier $(1+zs)^j$ on the removed block. Dropping the cross term fails in 182 of them. The general example and its growth estimates are written proofs.

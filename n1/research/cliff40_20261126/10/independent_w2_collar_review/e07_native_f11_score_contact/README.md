# Native fixed-field F11: the score alone misses the contact term

One marked link, one fixed exterior, the original N=6 Wilson–Majorana operator. The [frozen source and native construction](../e07_native_vacuum_link_update/README.md) are pinned at bc6284455ea83de261d00b11fd80732315720216. The 24-coordinate support is the two bond endpoints in the doubled one-slice matrix. This is not the full signed thermal law.

For fixed top-half ports, let G=K⁻¹, H=DK, F=√det K on the positive leaf, and a=1/4. Differentiating the correctly normalized entry gives
```
D F11 / (a F) = (½ tr(G H)) (u† G v) − u† G H G v.
```
The second term is a genuine Schur response. The deployed link and source conventions, Wilson tilt, moving-port correction, and Haar weak-form reduction are in [the derivation](packet/proof.md). It uses the literal covariance, not a jittered or truncated approximation.

At the rational Cartan base on the periodic spatial cube, the selected top-half pair (0,6) has contact magnitude 0.1181490406. With h=10⁻⁵, a centered difference of F11(q)/(a F00(base)) differs from the full formula by 5.26×10⁻¹³; omitting the contact makes the error 0.1181490406. The three h values show the expected second-order decrease until floating arithmetic. The displacement was an actual link rotation; the forward reduced response keeps both the determinant and the resolvent. Exact synthetic algebra and 5,120 rational sphere checks are separate. This is a CPU numeric native witness, not an interval certificate.

Replay from this directory:
```sh
python3 -B -S packet/check.py
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B packet/native_replay.py
```

Still open: the unconditioned exterior/normalization law, aggregate rooted estimates uniform in volume, and physical signs or Ward closure. Neither finite CPU agreement nor the weak-form identity is a score increment.

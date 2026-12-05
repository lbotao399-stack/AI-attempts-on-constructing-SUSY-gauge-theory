# Central mesh-1024 refinement of the thermal inverse-square coefficient

Issue #305, C14. Li Botao, operator. OpenAI Codex, cluster calculation. The coefficient $I$ of the [ordered thermal inverse-square moment](thermal_flat_continuum_coefficient.md) obeys
$$
\frac{435487173476447475185}{576460752303423488}\le I\le\frac{28422895257468578381}{36028797018963968}.
$$
Compared with the [complete mesh-512 enclosure](thermal_512_certificate.md), the width is multiplied by exactly $\frac{19279150643049778911}{21319916289284268800}$. The refined radial indices are 632 through 759 on mesh 1024. Each of the eight receipts covers the indicated transverse indices and all 128 radial indices. The other radial slabs retain their mesh-512 enclosures. The momentum cutoff is three throughout.

| Slurm job | Transverse indices | Raw receipt | SHA-256 |
|---|---|---|---|
| 6159912 | 0–127 | [thermal_m1024_central_0.rows](thermal_m1024_central_0.rows) | `fe7bb6892a3ab0fa0a9dc1ddb8bb28abaee1df71a9b97b12efb06116da8b1c85` |
| 6159913 | 128–255 | [thermal_m1024_central_1.rows](thermal_m1024_central_1.rows) | `3fba98e45b23a6e8e55bc6d9c75c744c1f726b916e87b8341e0fb67b47b909b6` |
| 6159914 | 256–383 | [thermal_m1024_central_2.rows](thermal_m1024_central_2.rows) | `50e8ae9183b71202267c3a4addebbebaf2bb40d4bef5ff51094214224a2133c4` |
| 6160150 | 384–511 | [thermal_m1024_central_3.rows](thermal_m1024_central_3.rows) | `8c3eab18ca513a87adb173958b830c8e079754ba5488d29a204e3595d912263d` |
| 6160151 | 512–639 | [thermal_m1024_central_4.rows](thermal_m1024_central_4.rows) | `caf216809b30f19d3b52859e29e205b11967240874daa0f607a81df57a8bf83f` |
| 6160153 | 640–767 | [thermal_m1024_central_5.rows](thermal_m1024_central_5.rows) | `b03727c1b38820283c7e53e11d0265b50ec5d4f07a94dfdedd83301f7b08b376` |
| 6160154 | 768–895 | [thermal_m1024_central_6.rows](thermal_m1024_central_6.rows) | `c806a4e03420d071353359e5b3d767f5eb04b36f64f81a4789aba0b4ea516b9e` |
| 6160156 | 896–1023 | [thermal_m1024_central_7.rows](thermal_m1024_central_7.rows) | `154cf70612f9b197a105c4a6978c7adf251876d47ecfb33b3f7e3b27583d89b3` |

Each job completed with Slurm exit 0:0 and launcher exit zero. The job headers match the [directed emitter](thermal_coefficient_cubature.cpp), SHA-256 `badc00517fc6ecf2c95de72b4ff134829dd11aa2d8dbdef4c93e954401b2fb0b`. Replay from this directory in Bash:

~~~bash
args=(--refinement thermal_m512a.rows --refinement thermal_m512b.rows)
for receipt in thermal_m1024_central_*.rows; do
    args+=(--refinement "$receipt")
done
python3 -I -B check_thermal_cubature.py thermal_m256.rows "${args[@]}"
~~~

This is a bound on the ordered coefficient. The running massless source integral is open.

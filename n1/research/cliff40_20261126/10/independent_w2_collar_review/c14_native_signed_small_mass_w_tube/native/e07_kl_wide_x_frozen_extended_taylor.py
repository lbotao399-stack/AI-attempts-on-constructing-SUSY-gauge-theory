from pathlib import Path
from fractions import Fraction as F
import hashlib,json
a=Path('e07_kl_wide_x_frozen_mass_one_secant.json')
b=Path('e07_kl_wide_x_actual_chart_gate.json')
assert hashlib.sha256(a.read_bytes()).hexdigest()=='24c1d13ef45088a75a766000c4b1f31f3c3bcba0724c184361c58b4d88ecd696'
assert hashlib.sha256(b.read_bytes()).hexdigest()=='895f5f656fb6c0f4bb8dea75c51346d7cdb31cfca015404efc582918cc517336'
radius=F('2.6e-9')
# Restore q/w-centered source green and true tiny node g bound at wider m.
J=F(12);gs=F('.00055');C=F('1.7')
assert F('2.2e-8')+2*C*gs*J*radius/(1-J*radius)<F('3e-8')
# Certified rational upper pads on original interval, not float receipt.
derivU=F('5.32860e-10')
assert F(str(json.loads(a.read_text())['mass_derivative_bound']))<derivU-F('1e-16')
M=F(json.loads(b.read_text())['Rsecond_bound'])
nom=F('-7.78637400944902e-18')
p=F('2.298125e-18')
top=nom+derivU*radius+M*radius*radius/2+p
assert top<F('-5e-19')
print('continued joint |m| <=',float(radius), 'margin',float(-top))

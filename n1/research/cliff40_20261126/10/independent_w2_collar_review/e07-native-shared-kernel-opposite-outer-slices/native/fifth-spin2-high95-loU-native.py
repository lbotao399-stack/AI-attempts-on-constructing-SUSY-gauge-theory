"""Predeclared second physical conditional: change q radius and relative q-s orientation, same w disk rule."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-conditional-w-native.py')
assert sha256(p.read_bytes()).hexdigest()=='ce0691da71a6cf2fff4098a5b24c10b0a0d9b01d0d799b703dbf7c561729e161'
s=p.read_text().replace("'3/5','4/5','0','0'","'4/5','3/5','0','0'").replace("'12/25','16/25','9/25','-12/25'","'171418267527673404/225531816700808245','128563700645755053/225531816700808245','-11258990679818240/45106363340161649','8444243009863680/45106363340161649'").replace('b*iv.cos(phi),-vy,b*iv.sin(phi)','b*iv.cos(phi),vy,b*iv.sin(phi)')
# The original word assertion remains unchanged because unit direction b_perp flips with w_y.
s=s.replace("exec(compile(s,str(p),'exec'),globals())", """s=s.replace('fifth-spin2-conditional-w-positive-receiver.json','fifth-spin2-high95-loU-receiver.json').replace('45273c66e6fc578a2740b36cacc3df9634bfb0338a375c01ba6d1d18cad5af04','1f8c03b6488eb6c03da52f33cc8cb3aa1306d06f182d0d0945b20d1cb92ffb5a').replace('F(4,5))*ws-ivf(F(3,5))*vy','F(42854566881918351,45106363340161649))*ws-ivf(F(14073738349772800,45106363340161649))*vy')
exec(compile(s,str(p),'exec'),globals())""")
exec(compile(s,str(p),'exec'),globals())

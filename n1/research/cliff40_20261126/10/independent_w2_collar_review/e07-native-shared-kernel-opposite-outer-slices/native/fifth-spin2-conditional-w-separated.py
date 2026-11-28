"""Predeclared second physical conditional: change q radius and relative q-s orientation, same w disk rule."""
from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-conditional-w-native.py')
assert sha256(p.read_bytes()).hexdigest()=='ce0691da71a6cf2fff4098a5b24c10b0a0d9b01d0d799b703dbf7c561729e161'
s=p.read_text().replace("'3/5','4/5','0','0'","'4/5','3/5','0','0'").replace("'12/25','16/25','9/25','-12/25'","'16/25','12/25','-12/25','9/25'").replace('b*iv.cos(phi),-vy,b*iv.sin(phi)','b*iv.cos(phi),vy,b*iv.sin(phi)')
# The original word assertion remains unchanged because unit direction b_perp flips with w_y.
exec(compile(s,str(p),'exec'),globals())
